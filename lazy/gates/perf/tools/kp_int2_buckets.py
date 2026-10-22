import re,collections,sys
samples=[];cur=None
for l in open(sys.argv[1]):
    if l.startswith('\t') or l.startswith(' '):
        p=l.split(None,1)
        if len(p)>=2 and cur is not None: cur.append(re.sub(r'_\d+$','',re.sub(r'\+0x[0-9a-f]+$','',p[1].strip())))
    else:
        if cur: samples.append(cur)
        cur=[]
if cur: samples.append(cur)
iters=int(sys.argv[2])
N=len(samples)
gc=re.compile(r'^(caml_(major|minor|oldify|empty_minor|gc_|sweep|mark|alloc_small|fl_|darken|call_gc|garbage|realloc|stat|update_young|memprof|alloc_shr|compact)|mark_slice|sweep_slice|clean_slice|caml_garbage|caml_oldify|do_some_marking|oldify|pool_|large_alloc|ephe_)|^\[unknown\]$')
names=re.compile(r'^(Bytestring\.|Kernames\.|LazyFront\.(eqb_|eq_ctor|eq_ind|eq_proj|eq_inst)|ReflectEq|caml_string_(equal|compare)|Universes\.)')
phase=collections.Counter(); bucket=collections.Counter(); selfc=collections.Counter(); nm=collections.Counter()
def cat(f):
    if re.match(r'^(VGDecl\.|ValueDecl\.|ValueDeclCache\.|ValueDriverBlock\.(vdecl_ind|vtele))',f): return 'decl'
    if re.match(r'^(VGWhnf\.|ValueOrigin\.vwhnf|ValueWhnf\.|IL[A-Za-z]*\.|VGUnfold1|ValueUnfold)',f): return 'machine'
    if re.match(r'^(ValueDriverBlock\.|VGView\.|ValueEngineView|ValueEngine\.)',f): return 'driver'
    return None
LOAD=re.compile(r'^(VGInstance\.vload|LazyFront\.|LazyIndex\.|IL\.iclosed|IL\.ifix_ok|BenchAll\.value_pre|BenchAll\.vb_load)')
for st in samples:
    leaf=st[0]
    b='other'
    for i,f in enumerate(st):
        c=cat(f)
        if c is None and (f.startswith('VGInject.')): c='decl'
        if c is None and LOAD.match(f) and 'anon_fn' not in f: c='load'
        if c:
            b=c
            if c=='machine':
                for g in st[i+1:]:
                    if g.startswith('ValueDriverBlock.'):
                        if g.startswith('ValueDriverBlock.vtelescope') or g.startswith('ValueDriverBlock.vdecl'): b='machine(type)'
                        break
            break
    ph='load' if b=='load' else 'run'
    if gc.match(leaf): b='GC'
    phase[ph]+=1; bucket[b]+=1; selfc[(ph,leaf)]+=1
    if names.match(leaf): nm[(ph,b)]+=1
ms=lambda c: 1000.0*c/4000/iters
print("samples",N,"iters",iters, {k:"%.2f ms"%ms(v) for k,v in phase.items()})
print("run buckets (ms/iter, % of run):")
R=phase['run']+phase['load']
for k,v in bucket.most_common(): print("  %-14s %6.2f ms %5.1f%%"%(k,ms(v),100*v/R))
print("name-equality self by bucket (ms):", {k[1]:"%.2f"%ms(v) for k,v in nm.items()}, "run total %.1f%%"%(100*sum(v for k,v in nm.items() if k[0]=='run')/max(R,1)))
for ph in ['load','run']:
    print("top self",ph)
    for (p,l),v in [x for x in selfc.most_common() if x[0][0]==ph][:12]: print("  %5.1f%% %s"%(100*v/phase[ph],l))
