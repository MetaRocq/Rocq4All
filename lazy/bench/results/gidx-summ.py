import sys, statistics as st
# usage: summ.py PREFIX  -> table of run-phase medians (median over rounds of median-of-9), unary/int ratio
p=sys.argv[1]
def load(k):
    d={}
    for line in open(f"{p}-{k}.tsv"):
        if line.startswith("#"): continue
        f=line.rstrip("\n").split("\t")
        if len(f)<12 or f[3]=="timeout": continue
        d.setdefault((f[1],f[2]),{"run":[], "tot":[]})
        d[(f[1],f[2])]["run"].append(float(f[10])); d[(f[1],f[2])]["tot"].append(float(f[5]))
    return d
I=load("int"); U=load("unary")
rows=[]
for k in I:
    if k in U: rows.append(k)
print("row\tside\tint run\tunary run\tratio\tint total\tunary total\t(per-round run ratios)")
for k in rows:
    ri=st.median(I[k]["run"]); ru=st.median(U[k]["run"])
    per=[f"{u/i:.2f}" for i,u in zip(I[k]["run"],U[k]["run"])]
    print(f"{k[0]}\t{k[1]}\t{ri:.3f}\t{ru:.3f}\t{ru/ri:.2f}\t{st.median(I[k]['tot']):.3f}\t{st.median(U[k]['tot']):.3f}\t{' '.join(per)}")
