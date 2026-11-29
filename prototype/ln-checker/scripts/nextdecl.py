# nextdecl.py EXPORT NAME [K] : print decl kind/name of the K decls following the first decl named NAME
import sys, json
names={0:''}; found=False; out=0; K=int(sys.argv[3]) if len(sys.argv)>3 else 6
for line in open(sys.argv[1]):
    if line.startswith('{"ie"') or line.startswith('{"il"'): continue
    o=json.loads(line)
    if 'in' in o:
        d=o.get('str') or o.get('num'); p=names.get(d['pre'],'?'); s=str(d.get('str',d.get('i')))
        names[o['in']]=(p+'.'+s) if p else s; continue
    if 'ie' in o or 'il' in o or 'meta' in o: continue
    k=list(o.keys())[0]; b=o[k]
    n=names.get(b.get('name'),'?') if isinstance(b,dict) and 'name' in b else str(b)[:200]
    if found: print(k,n,len(line)); out+=1
    if out>=K: break
    if n==sys.argv[2]: found=True; print('FOUND',k,n)
