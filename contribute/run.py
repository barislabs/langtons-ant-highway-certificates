"""BarisLabs M7 reproduction pilot. Python 3.11+, standard library only."""
import argparse, concurrent.futures, hashlib, json, os, re, shutil
import subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
WORK = ROOT / '.work'
COMMIT = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(obj):
    return (json.dumps(obj, sort_keys=True, separators=(',', ':'))+'\n').encode()


def atomic(path, data):
    tmp = path.with_suffix(path.suffix+'.tmp')
    tmp.write_bytes(data)
    tmp.replace(path)


def source(name):
    return Path(*name.split('.')).with_suffix('.lean')


def inputs():
    pins = (ROOT/'pins.json').read_bytes()
    for path, digest in json.loads(pins).items():
        need(sha((ROOT/path).read_bytes()) == digest, 'input changed '+path)
    data = json.loads((ROOT/'batch.json').read_bytes())
    need(data['row'] == [7, 0, 455, 126, 494311], 'not the archived pilot')
    need(len(data['parts']) == 27 and sum(map(len, data['parts'].values())) == 126,
         'wrong inventory')
    return data, sha(pins)


def report(data, pin, start, end, ticket):
    need(0 <= start < end <= 27, 'invalid part range')
    need(re.fullmatch('[a-z0-9-]{1,48}', ticket), 'ticket')
    parts = list(data['parts'])[start:end]
    return encode(dict(format=1, batch=data['row'], package=pin, lean=COMMIT,
                       ticket=ticket, start=start, end=end,
                       modules=[dict(name=m, source=sha((ROOT/source(m)).read_bytes()),
                                     declarations=data['parts'][m]) for m in parts]))


def diagnostics(log, expected):
    need(not re.search(r'sorry|error:|panic|declaration uses|failed to synthesize',
                       log, re.I), 'diagnostic in Lean log')
    pairs = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
    all_names = [n for n, _ in pairs] + re.findall(r"'([^']+)' does not depend on any axioms",log)
    need(all(all_names.count(n)==1 for n in expected), 'missing declaration')
    need(all(set(v.split(', ')) <= ALLOWED for _,v in pairs), 'axiom outside allowlist')


class Build:
    def __init__(self, pin, jobs):
        self.jobs = jobs
        self.env = dict(os.environ, LEAN_PATH=str(WORK), LEAN_NUM_THREADS='1')
        self.env.pop('LEAN_SRC_PATH', None)
        release = self.call(['lean','--version']).strip()
        need('version 4.36.0,' in release and 'commit '+COMMIT+',' in release, 'wrong Lean')
        root = Path(self.call(['lean','--print-prefix']).strip())/'bin'
        self.lean = str(root/'lean')
        self.checker = str(root/'leanchecker')
        self.pin = sha(encode([pin,release]))
        print(release, flush=True)

    def call(self, cmd):
        p = subprocess.run(cmd, env=self.env, cwd=ROOT, timeout=3600,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = p.stdout.decode('utf8','replace')
        if p.returncode:
            print(output[-1800:], file=sys.stderr)
            raise RuntimeError('failed '+str(cmd[-1]))
        return output

    def module(self, item):
        name, expected = item
        src = source(name)
        obj = WORK/src.with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        log = obj.with_suffix('.log')
        done = obj.with_suffix('.ok')
        def check():
            return encode([self.pin, sha(obj.read_bytes()), sha(log.read_bytes())])
        if done.is_file() and obj.is_file() and log.is_file() and done.read_bytes()==check():
            print('resume', name, flush=True)
            return
        start = time.monotonic()
        result = self.call([self.lean,'-j1','-s65536','-R',str(ROOT),'-o',str(obj),str(ROOT/src)])
        diagnostics(result,expected)
        atomic(log,result.encode())
        atomic(done,check())
        print('built',name,round(time.monotonic()-start,3),flush=True)

    def replay(self, name):
        start = time.monotonic()
        out = self.call([self.checker,'-v',name])
        need(out.splitlines()==['replaying '+name], 'unexpected replay '+name)
        print('replayed',name,round(time.monotonic()-start,3),flush=True)

    def build(self, data, start, end, join=False):
        for item in data['prefix'].items():
            self.module(item)
        parts = list(data['parts'].items())[start:end]
        with concurrent.futures.ThreadPoolExecutor(self.jobs) as pool:
            list(pool.map(self.module,parts))
        if join:
            need((start,end)==(0,27),'partial join')
            for item in data['final'].items():
                self.module(item)
        print('build complete', round(time.monotonic()-BEGIN,3), flush=True)
        modules = list(data['prefix'])+[m for m,_ in parts]
        with concurrent.futures.ThreadPoolExecutor(self.jobs) as pool:
            list(pool.map(self.replay,modules))
        if join:
            for name in data['final']:
                self.replay(name)
        print('replay complete',round(time.monotonic()-BEGIN,3),flush=True)


def worker():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('action',choices=['trial','work'])
    p.add_argument('--ticket')
    p.add_argument('--parts',nargs=2,type=int)
    p.add_argument('--jobs',type=int,choices=[1,2,3,4],default=1)
    args = p.parse_args()
    data,pin = inputs()
    if args.action=='trial':
        need(not args.ticket and not args.parts,'trial is local only')
        start,end,ticket = 26,27,'trial'
    else:
        need(args.ticket and args.ticket!='trial' and args.parts,'assignment required')
        start,end = args.parts
        ticket = args.ticket
    body = report(data,pin,start,end,ticket)
    Build(pin,args.jobs).build(data,start,end)
    if ticket!='trial':
        dst=WORK/(ticket+'.json')
        atomic(dst,body)
        print('Return only',dst.name,sha(body))
    else:
        print('Trial passed. Nothing to return.')


BEGIN = time.monotonic()
if __name__=='__main__':
    worker()
