#!/usr/bin/env python3
"""Build flat Lean modules from source with a preconfigured LEAN_PATH.
Usage: python3 verify.py [--jobs N] [--out build] [--direct]
The default uses lake env to resolve the pinned dependency graph.
"""
import sys,subprocess as s, re,concurrent.futures as cf,os,time,argparse,pathlib
from pathlib import Path
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--jobs',type=int,default=2)
ap.add_argument('--out',type=Path,default=Path('build'))
ap.add_argument('--direct',action='store_true')
args=ap.parse_args()
out=args.out.resolve()
out.mkdir(exist_ok=True,parents=True)
if list(out.glob('*.olean')):sys.exit('Provide a new --out directory for a clean check')
env=os.environ.copy()
if not args.direct:
 env['LEAN_PATH']=s.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()
env['LEAN_PATH']=str(out)+os.pathsep+env.get('LEAN_PATH','')
env.setdefault('LEAN_NUM_THREADS','2')
v=s.check_output(['lean','--version'],env=env,text=True)
print(v.strip(),flush=True)
if not re.search(r'version 4\.28\.0\b',v):sys.exit('Expected Lean 4.28.0')
mods={p.stem for p in Path('.').glob('*.lean')}
def imports(name):
 return set(re.findall(r'^import (\w+)\s*$',Path(name+'.lean').read_text(encoding='utf8'),re.M)) & mods
graph={m:imports(m) for m in mods}
def build(name):
 start=time.time()
 p=s.run(['lean','-o',str(out/(name+'.olean')),name+'.lean'],env=env,stdout=s.PIPE,stderr=s.STDOUT)
 (out/(name+'.log')).write_bytes(p.stdout)
 ok=p.returncode==0 and b'uses \x60sorry\x60' not in p.stdout and b'sorryAx' not in p.stdout
 print(name, 'PASS' if ok else 'FAIL',round(time.time()-start,2),flush=True)
 return ok
completed=set()
failed=set()
waiting=mods.copy()
active={}
with cf.ThreadPoolExecutor(args.jobs) as ex:
 while waiting or active:
  for m in sorted(waiting):
   if len(active)>=args.jobs:break
   if graph[m]<=completed:
    active[ex.submit(build,m)]=m;waiting.remove(m)
  if not active:break
  for fut in cf.wait(active,return_when=cf.FIRST_COMPLETED)[0]:
   (completed if fut.result() else failed).add(active.pop(fut))
print(f'{len(completed)} passed, {len(failed)} failed, {len(waiting)} blocked')
if failed or waiting:
 print('Failed',sorted(failed),'Blocked',sorted(waiting))
 sys.exit(1)
