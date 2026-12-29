"""Exact check of the bound in Python integers. It shares no code with the search or with gen.py.
python -I check.py code.txt [base|row|iso|free|twin]     a last word plants an error, the check must then fail
File: number of tables, isolated words, then the tables. A table without children lists words of C11^3 as (cell, word), a table with
children lists rows (cell, one cell per child, 59 = free place).
1  isolated words touch no other word
2  bottom up, which cells are really apart; the last cell must have no clash
3  a word weighs 1/(T-k) per fixed block, k = number of isolated words; total weight of the last cell above 1 proves Theta(C11)^3 >= T"""
import sys
L=open(sys.argv[1]).read().split('\n');p=0
def nxt():
    global p;p+=1;return list(map(int,L[p-1].split()))
n=nxt()[0];iso=nxt()[1:];nd=[]
for _ in range(n):
    h=nxt();k=h[0];nd.append((h[1:1+k],[tuple(nxt()) for _ in range(h[1+k])]))
bad=sys.argv[2] if len(sys.argv)>2 else ''
dec=lambda w:(w//121,w//11%11,w%11)
CL=[[all((a-b)%11 in(0,1,10) for a,b in zip(dec(x),dec(y))) for y in range(1331)] for x in range(1331)]
if bad=='base':
    c=nd[0][1];x=max(set(r[0] for r in c),key=[r[0] for r in c].count);u={r[1] for r in c if r[0]==x};c.append((x,next(w for w in range(1331) if w not in u and any(CL[w][v] for v in u) and not any(CL[w][z] for z in iso))))
if bad=='row':r=nd[-1][1];a=list(r[0]);b=r[1];r[0]=(a[0],)+b[1:-1]+(a[-1],);r[1]=(b[0],)+b[1:-1]+(a[-1],)
if bad=='iso':iso[0]=nd[0][1][0][1]
if bad=='free':r=nd[-1][1];r[0]=r[0][:2]+(59,)*(len(r[0])-2)
if bad=='twin':r=nd[-1][1];r.append(r[5])
def fail(m):print('FAIL',m);sys.exit(1)
if len(set(iso))!=len(iso) or any(CL[a][b] for a in iso for b in iso if a!=b):fail('isolated words clash')
FREE=59;AP=[];OK=[];NE=[];pairs=0
for i,(ch,rows) in enumerate(nd):
    ne={};
    for r in rows:
        if ch and any(c>=i for c in ch):fail('order')
        if not ch:
            if any(CL[r[1]][z] for z in iso):fail('word near an isolated one')
        elif any(x!=FREE and x not in NE[c] for c,x in zip(ch,r[1:])):continue
        ne.setdefault(r[0],[]).append(r[1:])
    NE.append(set(ne));cells=sorted(ne);ap=set();ok=set()
    if ch:sep=lambda r,s:any(x!=FREE and y!=FREE and (x,y) in AP[c] for c,x,y in zip(ch,r,s))
    else:sep=lambda r,s:not CL[r[0]][s[0]]
    for a in cells:
        l=ne[a];pairs+=len(l)*(len(l)-1)//2
        if all(all(x==FREE or x in OK[c] for c,x in zip(ch,r)) for r in l) and all(sep(l[u],l[v]) for u in range(len(l)) for v in range(u)):ok.add(a)
        for b in cells:
            if b<a:
                pairs+=len(l)*len(ne[b])
                if all(sep(r,s) for r in l for s in ne[b]):ap|={(a,b),(b,a)}
    AP.append(ap);OK.append(ok)
if 0 not in OK[-1]:fail('final set has a clash')
if any(all(x==FREE for x in r[1:]) for r in nd[-1][1] if r[0]==0):fail('empty word')
S=10**60
def weight(num,den):   # T = num/den; every product and sum rounded down
    q=S*den//(num-len(iso)*den);W=[]
    for i,(ch,rows) in enumerate(nd):
        w={FREE:S}
        for r in rows:
            if not ch:w[r[0]]=w.get(r[0],0)+q
            elif all(x==FREE or x in NE[c] for c,x in zip(ch,r[1:])):
                z=S
                for c,x in zip(ch,r[1:]):z=z*W[c][x]//S
                w[r[0]]=w.get(r[0],0)+z
        W.append(w)
    return W[-1][0]
D=10**20;lo,hi=148*D,150*D
while hi-lo>1:
    m=(lo+hi)//2
    if weight(m,D)>S:lo=m
    else:hi=m
a,b=0,10**21
while b-a>1:   # largest rate/1e20 with rate^3 <= T
    m=(a+b)//2
    if m**3<=lo*D*D:a=m
    else:b=m
print(f'VALID  {len(nd)} tables, {sum(len(r) for _,r in nd)} rows, {pairs} pairs, {len(iso)} isolated words');print('Theta(C11) >',f'{a//D}.{a%D:020d}')
