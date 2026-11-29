# sub.py EXPORT OUT seed_count name_suffix... : dependency-closed sub-export containing the decls whose name ends with one of the suffixes (dot-joined), plus the first seed_count decls.
import sys, re, mmap, array, json
X, OUT, SEED = sys.argv[1], sys.argv[2], int(sys.argv[3]); targets = sys.argv[4:]
f = open(X, 'rb'); mm = mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ)
ie_off = array.array('q'); names = {0: ''}; decls = []  # (offset)
name2decl = {}
rx_ie = re.compile(rb'"ie":(\d+)')
pos = 0; n = len(mm)
meta_end = mm.find(b'\n') + 1; pos = meta_end
rx_dn = re.compile(rb'"name":(\d+)')
while pos < n:
    e = mm.find(b'\n', pos)
    if e < 0: e = n
    c = mm[pos:pos+5]
    if c == b'{"in"':
        o = json.loads(mm[pos:e]); d = o.get('str') or o.get('num')
        p = names.get(d['pre'], '?'); s = str(d.get('str', d.get('i')))
        names[o['in']] = (p + '.' + s) if p else s
    elif c == b'{"il"':
        pass
    elif c == b'{"thm' or c == b'{"def' or c == b'{"ind' or c == b'{"opa' or c == b'{"axi' or c == b'{"quo':
        di = len(decls); decls.append(pos)
        line = mm[pos:e]
        # own names: top-level name, ctor names, rec names
        for m in rx_dn.finditer(line): name2decl.setdefault(int(m.group(1)), di)
    else:
        m = rx_ie.search(mm, pos, e)
        if m:
            i = int(m.group(1))
            while len(ie_off) <= i: ie_off.append(-1)
            ie_off[i] = pos
    pos = e + 1
sys.stderr.write('pass1 exprs=%d decls=%d names=%d\n' % (len(ie_off), len(decls), len(names)))
def line_at(p): return mm[p:mm.find(b'\n', p)]
rx_kid = re.compile(rb'"(arg|fn|body|type|value|struct|expr)":(\d+)')
rx_cn = re.compile(rb'"(const)":\{"name":(\d+)|"typeName":(\d+)')
rx_dexp = re.compile(rb'"(type|value|rhs)":(\d+)')
rx_dnames = re.compile(rb'"(all|induct|name|ctors)":(\[[0-9,]*\]|\d+)')
need_d = set(); need_e = set(); stack_d = []; stack_e = []
def add_d(i):
    if i is not None and i not in need_d: need_d.add(i); stack_d.append(i)
def add_name(nid): add_d(name2decl.get(nid))
for i in range(min(SEED, len(decls))): add_d(i)
rev = {}
for nid, s in names.items(): rev.setdefault(s, []).append(nid)
for t in targets:
    hits = [nid for s, l in rev.items() if s.endswith(t) for nid in l if nid in name2decl]
    sys.stderr.write('target %s -> %s\n' % (t, [names[h] for h in hits]))
    for h in hits: add_name(h)
while stack_d or stack_e:
    while stack_d:
        di = stack_d.pop(); line = line_at(decls[di])
        for m in rx_dexp.finditer(line):
            k = int(m.group(2))
            if k not in need_e: need_e.add(k); stack_e.append(k)
        for m in rx_dnames.finditer(line):
            for x in re.findall(rb'\d+', m.group(2)): add_name(int(x))
    while stack_e:
        k = stack_e.pop(); line = line_at(ie_off[k])
        for m in rx_kid.finditer(line):
            if m.group(1) == b'type' and line.startswith(b'{"ie') is False and False: pass
            c = int(m.group(2))
            if c not in need_e: need_e.add(c); stack_e.append(c)
        for m in rx_cn.finditer(line):
            add_name(int(m.group(2) or m.group(3)))
sys.stderr.write('closure decls=%d exprs=%d\n' % (len(need_d), len(need_e)))
newid = {o: i for i, o in enumerate(sorted(need_e))}
def ren(rx, line):
    return rx.sub(lambda m: b'"' + m.group(1) + b'":' + str(newid[int(m.group(2))]).encode(), line)
rx_kid2 = re.compile(rb'"(ie|arg|fn|body|type|value|struct|expr)":(\d+)')
with open(OUT, 'wb') as o:
    o.write(mm[0:meta_end])
    pos = meta_end
    while pos < n:  # names and levels in order
        e = mm.find(b'\n', pos)
        if e < 0: e = n
        c = mm[pos:pos+5]
        if c == b'{"in"' or c == b'{"il"': o.write(mm[pos:e+1])
        pos = e + 1
    for k in sorted(need_e):
        line = line_at(ie_off[k])
        # names inside exprs ("name":N in binders/const) are name ids: only rename expr keys
        o.write(ren(rx_kid2, line) + b'\n')
    for di in sorted(need_d):
        o.write(ren(rx_dexp, line_at(decls[di])) + b'\n')
sys.stderr.write('written\n')
