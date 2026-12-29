"""Rebuilds the code from the public certificate it started from and our changes.
python build_tables.py CERTIFICATE changes.json code.txt"""
import json,sys,hashlib
CERT='fd5f79d1a7091ed75ffa046fbf13871e4f02d880528bc4ad7e0c2867490e1f05'
FAM=[0]*8+[1]*2+[2]*8+[3]*8+[4]*16+[5]*8+[6]*8
MASK=[1,3,5,7,9,11,13,15,2,3,4,5,20,21,68,69,84,85,8,9,24,25,40,41,56,57,16,20,24,28,48,52,56,60,80,84,88,92,112,116,120,124,32,40,48,56,96,104,112,120,64,68,80,84,96,100,112,116]
_S=[0,1,3,2,4,6,5];_T={(FAM[a],MASK[a]):a for a in range(58)}
SIG=[_T[(_S[FAM[a]],sum(1<<_S[l] for l in range(7) if MASK[a]>>l&1))] for a in range(58)]+[58,59]   # the mirror on cells
def sources(cert,iso):
    """0, 1: the starting words and their mirror. then every table and its mirror. Rows as (cell, word) or (cell, cells of the children)."""
    leaf=[(o,w) for o,c in enumerate(cert['bases']['v']) for w in c if w not in iso];out=[leaf,[(SIG[o],w) for o,w in leaf]]
    for q in cert['nodes']:
        r=[(o,)+tuple(x) for o,c in enumerate(cert['tables'][q['table']]) for x in c];out+=[r,[tuple(SIG[x] for x in y) for y in r]]
    return out
def build(cert,ch):
    iso=ch['isolated'];src=sources(cert,set(iso));L=[str(len(ch['tables'])),f"{len(iso)} "+' '.join(map(str,iso))]
    for kids,s,drop,own in ch['tables']:
        d=set(drop);rows=sorted({tuple(r) for i,r in enumerate(src[s]) if i not in d} if s>=0 else set())+[];rows=sorted(set(rows)|{tuple(r) for r in own})
        L.append(' '.join(map(str,[len(kids)]+kids+[len(rows)])));L+=[' '.join(map(str,r)) for r in rows]
    return '\n'.join(L)+'\n'
if __name__=='__main__':
    raw=open(sys.argv[1],'rb').read();assert hashlib.sha256(raw).hexdigest()==CERT,'other certificate'
    t=build(json.loads(raw),json.load(open(sys.argv[2])));open(sys.argv[3],'w',newline='\n').write(t);print('code.txt sha256',hashlib.sha256(t.encode()).hexdigest())
