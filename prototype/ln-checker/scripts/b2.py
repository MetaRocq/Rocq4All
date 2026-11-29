#!/usr/bin/env python3
"""b2.py CHECKER INPUT.ndjson LABEL [LIMIT=600]: b1.py plus a stall timeout.
LIMIT: per-declaration deadline from a "start" event to its result (as in b1.py).
B1STALL (default 600 s): deadline since the LAST progress event of any kind (or since launch
before the first event). This covers translation, which runs before "start". On expiry the
result JSON gets status 'stall_timeout' with the last event, last declaration seen, RSS/VM,
/proc state; then the checker is killed by pid. No stack sampler is installed (no gdb/eu-stack).
RLIMIT_AS from B1AS_GB (default 8). Writes R/B1.LABEL.{progress,stdout,stderr,result.json}."""
import sys,os,subprocess,time,json,resource
chk,inp,label=sys.argv[1:4]; limit=float(sys.argv[4]) if len(sys.argv)>4 else 600.0
stall=float(os.environ.get("B1STALL","600"))
R=os.environ.get("B1OUT",'.'); prog=f'{R}/B1.{label}.progress'
if os.path.exists(prog): os.remove(prog)
def pre():
    g=int(os.environ.get("B1AS_GB","8"))<<30
    resource.setrlimit(resource.RLIMIT_AS,(g,g)); resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    h=resource.getrlimit(resource.RLIMIT_STACK)[1]; resource.setrlimit(resource.RLIMIT_STACK,(h,h))
env=dict(os.environ,ROCQ4ALL_PROGRESS_FILE=prog)
t0=time.time()
p=subprocess.Popen([chk,'--incremental','--lean',inp],stdout=open(f'{R}/B1.{label}.stdout','w'),stderr=open(f'{R}/B1.{label}.stderr','w'),env=env,preexec_fn=pre)
off=0; cur=None; curt=None; status=None; buf=b''; last=None; lastt=t0; lastdecl=None
def drain():
    global off,cur,curt,buf,last,lastt,lastdecl
    try:
        with open(prog,'rb') as f:
            f.seek(off); d=f.read(); off+=len(d)
    except FileNotFoundError: return
    buf+=d; lines=buf.split(b'\n'); buf=lines.pop()
    for l in lines:
        if not l: continue
        e=json.loads(l); last=e; lastt=time.time(); lastdecl=e.get('declaration',lastdecl)
        if e['event']=='start': cur=e['declaration']; curt=e['timestamp_unix_seconds']
        else: cur=None
def procinfo(pid):
    info={}
    try:
        for l in open(f'/proc/{pid}/status'):
            k=l.split(':')[0]
            if k in ('State','VmRSS','VmHWM','VmSize','VmPeak'): info[k]=l.split(':',1)[1].strip()
        info['wchan']=open(f'/proc/{pid}/wchan').read().strip()
        st=open(f'/proc/{pid}/stat').read().rsplit(')',1)[1].split()
        tck=os.sysconf('SC_CLK_TCK'); info['utime_s']=int(st[11])/tck; info['stime_s']=int(st[12])/tck
    except OSError as ex: info['error']=str(ex)
    return info
stallinfo=None
while True:
    rc=p.poll(); drain()
    if rc is not None: status='exit'; break
    now=time.time()
    if cur is not None and now-curt>limit:
        p.kill(); p.wait(); rc=p.returncode; status='declaration_timeout'; break
    if now-lastt>stall:
        stallinfo=dict(stall_limit=stall,seconds_since_last_event=now-lastt,last_event=last,
                       last_declaration=lastdecl,inside_declaration=cur,proc=procinfo(p.pid),stack_sample=None)
        p.kill(); p.wait(); rc=p.returncode; status='stall_timeout'; break
    time.sleep(0.5)
drain()
out=open(f'{R}/B1.{label}.stdout').read().strip().split('\n')
res=dict(label=label,input=inp,status=status,returncode=rc,seconds=time.time()-t0,limit=limit,stall_limit=stall,verdict=out[-1] if out else '',
 timed_out_declaration=cur if status=='declaration_timeout' else None,stall=stallinfo,
 maxrss_kb=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
json.dump(res,open(f'{R}/B1.{label}.result.json','w'),indent=1); print(json.dumps(res))
