# Per-declaration line counts and dependency closures for AnTT sources. Usage (needs OUT.json): run from the directory holding
# svm-antt/ and percolator-rattle/: python3 percolator-rattle/tools/antt_loc.py OUT.json Ins/Promises:cancel-promise ...
import re,sys,glob
files=glob.glob('svm-antt/src/**/*.antt',recursive=True)+glob.glob('percolator-rattle/src/**/*.antt',recursive=True)
decl={}
for f in files:
    t=open(f).read().split('\n')
    starts=[i for i,l in enumerate(t) if re.match(r'^((unfoldable|abbrev|instance) )*(pub )?(record |data |ruleset )?[^\s\-][^\s]* :',l) or re.match(r'^pub (record|data|ruleset) ',l) or re.match(r'^(abbrev |unfoldable )?pub ruleset',l)]
    for k,i in enumerate(starts):
        m=re.match(r'^((unfoldable|abbrev|instance) )*(pub )?(record |data |ruleset )?([^\s]+)',t[i]); name=m.group(5)
        j=starts[k+1] if k+1<len(starts) else len(t)
        # strip trailing comment/blank lines (belong to next decl)
        while j>i+1 and (t[j-1].strip()=='' or t[j-1].startswith('--')): j-=1
        decl[f.split('src/')[1].replace('.antt','')+':'+name]=(f,i+1,j-i,t[i:j])
import json
json.dump({k:(v[0],v[1],v[2]) for k,v in decl.items()},open(sys.argv[1],'w'))
# dependency closure into svm-antt
def deps(n,seen):
    if n in seen or n not in decl: return
    seen.add(n)
    body=' '.join(decl[n][3])
    for m in decl:
        bare=m.split(':')[1]
        if m!=n and bare!=n.split(":")[1] and re.search(r'(?<![\w\-.])'+re.escape(bare)+r'(?![\w\-])',body): deps(m,seen)
for n in sys.argv[2:]:
    s=set(); deps(n,s)
    gen=sum(decl[m][2] for m in s if decl[m][0].startswith('svm-antt'))
    loc=sum(decl[m][2] for m in s if m==n)
    proof=sum(decl[m][2] for m in s if m.split(":")[0] in ("Ins/Promises","Vault/Promises","SharePool","Linked","ByteLevel"))
    print(f"{n}|{decl[n][1]}|{decl[n][2]}|{proof}|{gen}")
