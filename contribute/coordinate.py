"""Single trusted operator for a reproduction pilot, independent of production."""
from pathlib import Path
import argparse, sqlite3, sys, re, time
sys.path.insert(0,str(Path(__file__).resolve().parent))
import run as r


def process(args):
    data,pin = r.inputs()
    r.WORK.mkdir(exist_ok=True)
    db=sqlite3.connect(r.WORK/'pilot.sqlite',isolation_level=None)
    db.execute('CREATE TABLE IF NOT EXISTS jobs(ticket TEXT PRIMARY KEY, lo INTEGER, '
               'hi INTEGER, pin TEXT, state TEXT, digest TEXT)')
    db.execute('BEGIN IMMEDIATE')
    try:
        records=db.execute('SELECT * FROM jobs ORDER BY lo').fetchall()
        r.need(all(rec[3]==pin for rec in records),'different kit, use separate directory')
        if args.action=='list':
            for rec in records:
                print(*rec)
        elif args.action=='assign':
            lo,hi=args.parts
            r.need(re.fullmatch(r'pilot-[a-z0-9][a-z0-9-]{0,40}',args.ticket),
                   'use a unique pilot- ticket')
            body=r.report(data,pin,lo,hi,args.ticket)
            for ticket,start,end,_,state,_ in records:
                r.need(ticket!=args.ticket,'ticket reused')
                r.need(state=='cancelled' or end<=lo or start>=hi,'overlap')
            db.execute('INSERT INTO jobs VALUES (?,?,?,?,?,?)',
                       (args.ticket,lo,hi,pin,'assigned',r.sha(body)))
            print('python -I run.py work --ticket',args.ticket,'--parts',lo,hi)
        elif args.action in ('cancel','receive'):
            row=db.execute('SELECT lo,hi,state,digest FROM jobs WHERE ticket=?',
                           (args.ticket,)).fetchone()
            r.need(row and row[2]=='assigned','unknown, duplicate or closed ticket')
            state='cancelled'
            if args.action=='receive':
                expected=r.report(data,pin,row[0],row[1],args.ticket)
                r.need(args.file.is_file() and not args.file.is_symlink(),'regular file only')
                with args.file.open('rb') as f:
                    r.need(f.read(len(expected)+1)==expected and r.sha(expected)==row[3],
                           'receipt differs from the canonical version')
                state='reported'
            db.execute('UPDATE jobs SET state=? WHERE ticket=?',(state,args.ticket))
            print(args.ticket,state)
        elif args.action=='verify':
            i=0
            for ticket,start,end,_,state,digest in records:
                if state=='cancelled':
                    continue
                r.need(state=='reported' and start==i and end>i,'incomplete or already verified')
                r.need(r.sha(r.report(data,pin,start,end,ticket))==digest,'registry mismatch')
                i=end
            r.need(i==27,'incomplete coverage')
            r.Build(pin,args.jobs).build(data,0,27,True)
            db.execute("UPDATE jobs SET state='verified' WHERE state='reported'")
            print('Verified locally: Langton.Cai7.T0.interval and highway')
        db.commit()
    finally:
        db.close()


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest='action',required=True)
    sub.add_parser('list')
    for action in ['assign','receive','cancel']:
        q=sub.add_parser(action)
        q.add_argument('ticket')
        if action=='assign':
            q.add_argument('parts',nargs=2,type=int)
        elif action=='receive':
            q.add_argument('file',type=Path)
    sub.add_parser('verify').add_argument('--jobs',type=int,choices=[1,2,3,4],default=1)
    process(p.parse_args())
