#!/usr/bin/env python3
"""b1.py CHECKER INPUT.ndjson LABEL [LIMIT=600]: production checker (--incremental --lean) on a whole export with a per-declaration
deadline enforced from ROCQ4ALL_PROGRESS_FILE (arena.py style: budget reset per declaration, no global timeout). 8 GB address space.
Writes out/B1.LABEL.progress, out/B1.LABEL.stdout/.stderr, out/B1.LABEL.result.json"""
import sys,os,subprocess,time,json,resource,signal
chk,inp,label=sys.argv[1:4]; limit=float(sys.argv[4]) if len(sys.argv)>4 else 600.0
R=os.environ.get('B1OUT','.'); prog=f'{R}/B1.{label}.progress'
if os.path.exists(prog): os.remove(prog)
def pre():
    resource.setrlimit(resource.RLIMIT_AS,(int(os.environ.get("B1AS_GB","8"))<<30,int(os.environ.get("B1AS_GB","8"))<<30)); resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    h=resource.getrlimit(resource.RLIMIT_STACK)[1]; resource.setrlimit(resource.RLIMIT_STACK,(h,h))
env=dict(os.environ,ROCQ4ALL_PROGRESS_FILE=prog)
t0=time.time()
p=subprocess.Popen([chk,'--incremental','--lean',inp],stdout=open(f'{R}/B1.{label}.stdout','w'),stderr=open(f'{R}/B1.{label}.stderr','w'),env=env,preexec_fn=pre)
off=0; cur=None; curt=None; status=None; buf=b''
def drain():
    global off,cur,curt,buf
    try:
        with open(prog,'rb') as f:
            f.seek(off); d=f.read(); off+=len(d)
    except FileNotFoundError: return
    buf+=d; lines=buf.split(b'\n'); buf=lines.pop()
    for l in lines:
        if not l: continue
        e=json.loads(l)
        if e['event']=='start': cur=e['declaration']; curt=e['timestamp_unix_seconds']
        else: cur=None
while True:
    rc=p.poll(); drain()
    if rc is not None: status='exit'; break
    if cur is not None and time.time()-curt>limit:
        p.kill(); p.wait(); rc=p.returncode; status='declaration_timeout'; break
    time.sleep(0.5)
drain()
out=open(f'{R}/B1.{label}.stdout').read().strip().split('\n')
res=dict(label=label,input=inp,status=status,returncode=rc,seconds=time.time()-t0,limit=limit,verdict=out[-1] if out else '',timed_out_declaration=cur if status=='declaration_timeout' else None,
 maxrss_kb=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
json.dump(res,open(f'{R}/B1.{label}.result.json','w'),indent=1); print(json.dumps(res))
