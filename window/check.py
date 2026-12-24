"""Check source hashes and all window witnesses. Python 3.10+ and Node.js 24."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
def check(ok, message):
    if not ok:
        raise ValueError(message)
def call(*args):
    print('Running',*args,flush=True)
    return subprocess.check_output(args,cwd=root,text=True)
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--quick',action='store_true',help='Omit the two long anchor replays')
    args=parser.parse_args()
    for line in (root/'SHA256SUMS').read_text(encoding='ascii').splitlines():
        key,name = line.split('  ',1)
        check(hashlib.sha256((root/name).read_bytes()).hexdigest()==key,name)
    r=root/'audit-residues'
    for f in ['finite.json','verdict.json']:
        check((r/f).read_bytes()==(root/'audit-directions/all-directions'/f).read_bytes(),f)
    flags=['--windows'] if args.quick else []
    count=0
    for name in ['audit-cross','audit-directions']:
        result=json.loads(call('node',name+'/verify.cjs',*flags))
        print(result['windows'])
        count+=result['windows']['ok']
    check(count==130460,'census')
    exception=json.loads(call('node','audit-residues/verify.cjs'))
    check(exception==json.loads((r/'verified.json').read_bytes()),'residue report')
    print(call('node','audit-residues/test.cjs').strip())
    print(call('node','interop-24/contacts.cjs').strip())
    print(call(sys.executable,'-B','interop-24/cross-check.py').strip())
    print('PASS',count,'window entries, 22 residue proofs.',
          'Quick mode omits the long replays.' if flags else 'Full replay complete.')
if __name__=='__main__':
    main()
