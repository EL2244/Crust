# Heuristic per-theorem line counts and Percolator/Verify closures for percolator-lean. Run inside a
# percolator-lean checkout with origin/main fetched: python3 lean_loc.py THEOREM...
import subprocess,re,sys
files=[f for f in subprocess.run(['git','ls-tree','-r','--name-only','origin/main','Percolator/Verify'],capture_output=True,text=True).stdout.split() if f.endswith('.lean')]
decl={}; byname={}
hdr=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(theorem|lemma|def|abbrev|structure|inductive|instance)\s+([^\s:({\[]+)')
for f in files:
    t=subprocess.run(['git','show','origin/main:'+f],capture_output=True,text=True).stdout.split('\n')
    st=[(i,hdr.match(l)) for i,l in enumerate(t)]
    st=[(i,m) for i,m in st if m]
    for k,(i,m) in enumerate(st):
        j=st[k+1][0] if k+1<len(st) else len(t)
        name=m.group(2); short=name.split('.')[-1]
        key=f+':'+name
        decl[key]=(f,i+1,j-i,'\n'.join(t[i:j]))
        byname.setdefault(short,[]).append(key)
tok=re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*")
def closure(k):
    seen=set(); st=[k]
    while st:
        x=st.pop()
        if x in seen: continue
        seen.add(x)
        for w in set(tok.findall(decl[x][3])):
            cs=byname.get(w.split('.')[-1],[])
            if len(cs)!=1 or len(w.split('.')[-1])<6: cs=[c for c in byname.get(w,[])] if w in byname and '.' in w else []
            for c in cs:
                if c not in seen: st.append(c)
    return seen
for n in sys.argv[1:]:
    ks=[k for k in decl if k.split(':')[1].split('.')[-1]==n]
    if not ks: print(n,'?'); continue
    k=ks[0]; c=closure(k)
    print(f"{n}|{decl[k][0]}:{decl[k][1]}|{decl[k][2]}|{sum(decl[x][2] for x in c)}|{len(c)}")
