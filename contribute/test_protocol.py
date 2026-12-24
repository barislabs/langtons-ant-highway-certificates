"""Offline receiver tests in a disposable copy. No actual assignments or imported code."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
import run as worker

def test(tmp):
    kit=tmp/'pilot'
    shutil.copytree(root,kit,ignore=shutil.ignore_patterns('.work','__pycache__','.git'))
    def action(*args,error=None):
        p=subprocess.run([sys.executable,'-I','coordinate.py',*args],cwd=kit,
                         capture_output=True,text=True,timeout=20)
        if error is None:
            worker.need(p.returncode==0,p.stderr)
        else:
            worker.need(p.returncode!=0 and error in p.stderr,repr((args,p.stderr)))
            print('rejected',error)
        return p.stdout

    data,pin=worker.inputs()
    action('assign','nul','0','1',error='pilot-')
    action('assign','pilot-a','0','13')
    action('assign','pilot-b','12','27',error='overlap')
    action('assign','pilot-x','13','28',error='invalid part range')
    action('assign','pilot-z','13','27')
    action('cancel','pilot-z')
    action('assign','pilot-b','13','27')
    action('assign','pilot-z','1','2',error='overlap')
    f=tmp/'report.json'
    body=worker.report(data,pin,0,13,'pilot-a')
    for item in (body[:-1],body+b'\n',b'MZ',body*100,
                 body.replace(worker.COMMIT.encode(),b'0'*40),
                 body.replace(pin.encode(),b'1'*64),
                 body.replace(b'Part0',b'Part9')):
        f.write_bytes(item)
        action('receive','pilot-a',str(f),error='receipt differs')
    f.write_bytes(body)
    action('receive','pilot-a',str(f))
    action('receive','pilot-a',str(f),error='duplicate')
    action('receive','pilot-z',str(f),error='closed')
    action('receive','pilot-b',str(f),error='receipt differs')
    action('verify',error='incomplete')
    worker.need('reported' in action('list'),'lost state')
    (kit/'lean-toolchain').write_bytes(b'unpinned')
    action('list',error='input changed')
    print('PASS. A matching report alone never verifies a proof.')

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as t:
        test(Path(t))
