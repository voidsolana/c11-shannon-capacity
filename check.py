"""Exact check of the bound. No floating point in any decision.
python -I check.py CERTIFICATE OUT.json|- [base|table|row|root]     the last word plants an error, the check must then fail
1  works out from the words up which cells are apart (the labels in the certificate are not used); the final set must have no clash
2  rebuilds the published size, then the size without k isolated words, for every k
3  Theta(C11)^3 >= size^(1/71) + k, with integer roots rounded down"""
import json,sys,math,random
import numpy as np
sys.set_int_max_str_digits(0)
d=json.load(open(sys.argv[1]));sab=len(sys.argv)>3;random.seed(5)
S=np.array(d['sep'],dtype=bool);assert S.shape==(58,58) and (S==S.T).all() and not S.diagonal().any()
B=[list(c) for c in d['bases']['v']];T=d['tables']
if sab:
    k=sys.argv[3]
    if k=='base':B[1].append(next(w for w in range(1331) if w not in B[1]))
    if k=='table':
        c=max(T['n17'],key=len);c.append(list(c[0]))
    if k=='root':
        t=T[d['nodes'][-1]['table']][0];t.append(list(t[0]))
    if k=='row':
        c=max(T['n10'],key=len);r=c[3];r[0]=c[4][0];r[1]=c[4][1];r[2]=c[4][2]
P=lambda l:np.array([(w//121,w//11%11,w%11) for w in l],dtype=int).reshape(-1,3)
def clash(a,b):
    x=(P(a)[:,None]-P(b)[None])%11;return ((x<=1)|(x==10)).all(2)
def bad(m):print('FAIL',m);sys.exit(1)
pairs=0
# label-free: REAL[n][a,b] = every word of cell a is apart from every word of cell b; OK[n][a] = cell a is clash-free inside. Computed upwards, their labels are never used
RS=np.zeros((58,58),bool);RO=np.zeros(58,bool);NE=np.array([len(c)>0 for c in B])
for a in range(58):
    RO[a]=not B[a] or (len(set(B[a]))==len(B[a]) and clash(B[a],B[a]).sum()==len(B[a]))
    for b in range(58):RS[a,b]=a!=b and (not B[a] or not B[b] or not clash(B[a],B[b]).any())
real={'v':RS};okk={'v':RO};full={'v':NE};dim={'v':1}
for q in d['nodes']:
    ch=q['children'];assert all(c in real for c in ch) and q['name'] not in real
    t=T[q['table']];rows=[(i,r) for i,c in enumerate(t) for r in c if all(full[x][y] for x,y in zip(ch,r))]
    lab=np.array([i for i,_ in rows]);R=np.array([r for _,r in rows]);assert R.shape[1]==len(ch) and R.min()>=0 and R.max()<58
    ap=np.zeros((len(lab),len(lab)),bool);good=np.ones(len(lab),bool)
    for c,x in enumerate(ch):ap|=real[x][R[:,c][:,None],R[:,c][None]];good&=okk[x][R[:,c]]
    I=np.zeros((58,len(lab)),int);I[lab,np.arange(len(lab))]=1
    non=I@(~ap).astype(int)@I.T;inn=np.array([non[a,a]-I[a].sum() for a in range(58)])   # a row is never apart from itself: taken off
    rs=non==0;np.fill_diagonal(rs,False)
    real[q['name']]=rs;okk[q['name']]=(inn==0)&(I@(~good).astype(int)==0);full[q['name']]=I.sum(1)>0
    pairs+=len(lab)*(len(lab)-1)//2;dim[q['name']]=sum(dim[c] for c in ch)
E=dim[d['root']];assert 3*E==d['dimension']
if not okk[d['root']][0]:bad('final set has a clash')
print('certificate valid, labels not trusted:',len(d['nodes']),'tables,',pairs,'row pairs, blocks',E)
pool=sorted({w for c in B for w in c});C=clash(pool,pool);iso=[w for w,r in zip(pool,C) if r.sum()==1]
def size(drop):
    N={'v':[sum(w not in drop for w in c) for c in B]}
    for q in d['nodes']:
        c=[N[x] for x in q['children']];o=[]
        for cell in T[q['table']]:
            s=0
            for r in cell:
                p=1
                for x,y in zip(c,r):p*=x[y]
                s+=p
            o.append(s)
        N[q['name']]=o
    return N[d['root']][0]
assert size(())==int(d['M']);print('their size rebuilt exactly')
def root(n,k):
    lo,hi=0,1<<(n.bit_length()//k+1)
    while lo<hi:
        m=(lo+hi+1)//2
        if m**k<=n:lo=m
        else:hi=m-1
    return lo
Q=10**40;best=None
for k in range(len(iso)+1):
    M=size(set(iso[:k]));p=root(M*Q**E,E);t=root((p+k*Q)*Q**2,3)   # floor of 10^40 * rate
    assert p**E<=M*Q**E and t**3<=(p+k*Q)*Q**2
    if best is None or t>best[0]:best=(t,k,M,p)
t,k,M,p=best;f=lambda x,n=30:str(x)[0]+'.'+str(x)[1:n+1]
print('words taken out',k,iso[:k]);print('set left',M);print('NEW   Theta(C11) >=',f(t))
old=5295569594446965956176085820353*10**10;print('OLD   Theta(C11) >  5.295569594446965956176085820352');print('beats it (integers):',t>old,'gain',(t-old)/1e40)
print('ceiling 5.3863, sane:',t<53863*10**36)
if not sab and sys.argv[2]!='-':json.dump({'cycle':11,'words_out':iso[:k],'blocks':E,'set_left':str(M),'floor_1e40_rate':str(t),'base':'zpsparks2026/falsifai-c11-shannon-capacity certificate.json'},open(sys.argv[2],'w'),indent=1)
