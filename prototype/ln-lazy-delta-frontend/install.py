# replaces the ld_wrap block in exp/TemplateLNNatShortcut.ml by ld_wrap.ml
f='/tmp/claude-1004/r188/ld3/exp/TemplateLNNatShortcut.ml'
L=open(f).read().split('\n')
i=next(k for k,x in enumerate(L) if x.startswith('    exception Ld_fb'))
j=next(k for k,x in enumerate(L) if x.startswith('    let dbg_lazy_wrap'))
new=open('/tmp/claude-1004/r188/ld3/ld_wrap.ml').read().rstrip('\n').split('\n')
open(f,'w').write('\n'.join(L[:i]+new+L[j:]))
print('installed',len(new),'lines at',i+1)
