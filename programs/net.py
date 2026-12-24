"""Explicit ReLU networks: z -> ReLU(A z + b), integer weights, constant depth.
Neural Permutation and 2-AND with at most two active inputs, on encodings that are
sums of one fixed 0/1 vector per active feature."""
import numpy as np, scipy.sparse as sp, math, itertools, sys, random
class Net:
    def __init__(s, nin): s.layers=[]; s.nin=nin
    def layer(s, rows):            # rows: list of (dict or (idx,val) , bias)
        I,J,V,B=[],[],[],[]
        for r,(c,b) in enumerate(rows):
            idx,val = (list(c.keys()),list(c.values())) if isinstance(c,dict) else c
            I.append(np.full(len(idx),r)); J.append(np.asarray(idx,dtype=np.int64)); V.append(np.asarray(val,dtype=np.int64)); B.append(b)
        n = s.nin if not s.layers else s.layers[-1][0].shape[0]
        A=sp.csr_matrix((np.concatenate(V),(np.concatenate(I),np.concatenate(J))),shape=(len(rows),n),dtype=np.int64)
        s.layers.append((A,np.array(B,dtype=np.int64)))
    def __call__(s,X):             # X: nin x batch
        for A,b in s.layers: X=np.maximum(A@X+b[:,None],0)
        return X
    def width(s): return max([s.nin]+[A.shape[0] for A,_ in s.layers])
    def bits(s):
        """Size as in the paper: D layers of n*n weights and n biases, n = width, unused entries zero.
        A zero costs 1 bit and a nonzero integer a costs 3 + 2*floor(log2|a|)."""
        n=s.width(); t=len(s.layers)*(n*n+n)
        for A,b in s.layers:
            for x in (A.data,b): t+=int((2+2*np.floor(np.log2(np.abs(x[x!=0])))).sum())
        return t
    def params(s): return len(s.layers)*(s.width()**2+s.width())
def lin(*terms):                   # linear combination of forms
    o={}
    for c,f in terms:
        for k,v in f.items():
            o[k]=o.get(k,0)+c*v
    return {k:v for k,v in o.items() if v}
class B:                           # builder: named linear forms over the current layer
    def __init__(s,nin): s.net=Net(nin)
    def step(s,new,keep):          # new: list of (form,bias); keep: list of forms with values >=0, carried over
        rows=list(new)+[(f,0) for f in keep]; s.net.layer(rows)
        k=len(new); return [{i:1} for i in range(k)],[{k+i:1} for i in range(len(keep))]
# ---- code: bits | (1-bit_k)*bit_l | count | Reed-Solomon one-hot part (for linear readout)
def gf_mul(a,b,s,poly):
    r=0
    while b:
        if b&1: r^=a
        a<<=1
        if a>>s: a^=poly
        b>>=1
    return r
POLY={2:7,3:11,4:19,5:37,6:67}
class Code:
    def __init__(c,L):
        c.L=L; c.s=max(2,math.ceil(math.log2(max(2,L)))); c.s=min(c.s,6); c.kap=math.ceil(L/c.s); c.K=min(4*c.kap,2**c.s)
        while c.K<2*(c.kap-1)+1: c.s+=1; c.kap=math.ceil(L/c.s); c.K=min(4*c.kap,2**c.s)
        c.pairs=[(k,l) for k in range(L) for l in range(L) if k!=l]; c.dim=L+len(c.pairs)+1+c.K*2**c.s
        c.par=[]                   # GF(2) matrix: each symbol bit as a set of message bits
        for p in range(c.K):
            pw=[1]
            for _ in range(c.kap-1): pw.append(gf_mul(pw[-1],p,c.s,POLY[c.s]))
            for o in range(c.s):
                c.par.append([g*c.s+h for g in range(c.kap) for h in range(c.s) if g*c.s+h<L and (gf_mul(pw[g],1<<h,c.s,POLY[c.s])>>o)&1])
    def bits(c,i): return [(i>>(c.L-1-k))&1 for k in range(c.L)]
    def enc(c,i):
        b=c.bits(i); x=b+[(1-b[k])*b[l] for k,l in c.pairs]+[1]; q=2**c.s; o=[0]*(c.K*q)
        for p in range(c.K):
            v=sum((sum(b[t] for t in c.par[p*c.s+o_])&1)<<o_ for o_ in range(c.s)); o[p*q+v]=1
        return np.array(x+o,dtype=np.int64)
def parity_neurons(bits):          # z=sum bits; parity = z-2R(z-1)+2R(z-2)-...
    z=lin(*[(1,b) for b in bits]); return [(z,-t) for t in range(1,len(bits))],z
def parity_form(z,rs): return lin((1,z),*[(2*(-1)**(t+1),r) for t,r in enumerate(rs)])
def separate(bd,c):
    L=c.L; S=[{i:1} for i in range(L)]; Q={p:{L+i:1} for i,p in enumerate(c.pairs)}; cnt={L+len(c.pairs):1}
    keep=S+list(Q.values())+[cnt]
    n,k=bd.step([(f,-1) for f in S]+[(cnt,-1)],keep)
    U,c2=n[:L],n[L]; S,Qv,cnt=k[:L],k[L:-1],k[-1]
    n,k=bd.step([(lin((1,S[l]),(-2,U[l]),(1,c2)),-1) for l in range(L)],S+Qv+[cnt,c2]); D=n; S,Qv,cnt,c2=k[:L],k[L:-2],k[-2],k[-1]
    n,k=bd.step([(lin((1,D[t]),*[(-1,D[r]) for r in range(t)]),0) for t in range(L)],S+Qv+[cnt,c2]); F=n; S,Qv,cnt,c2=k[:L],k[L:-2],k[-2],k[-1]
    n,k=bd.step([(lin((2,F[a]),(1,Qv[i])),-2) for i,(a,b) in enumerate(c.pairs)]+[(lin((1,S[l]),(-2,c2)),0) for l in range(L)],S+[cnt,c2])
    G,H=n[:len(c.pairs)],n[len(c.pairs):]; S,cnt,c2=k[:L],k[L],k[L+1]
    a=[lin((1,H[l]),*[(1,G[i]) for i,(x,y) in enumerate(c.pairs) if y==l]) for l in range(L)]
    b=[lin((1,S[l]),(-1,a[l])) for l in range(L)]
    return a,lin((1,cnt),(-1,c2)),b,c2
def lookups(bd,jobs,keep):
    """jobs: (address bit forms, valid form, table[addr] -> payload bits as 0/1 array). Weights 0/1 in the big matrix."""
    new,info=[],[]
    for ad,v,T in jobs:
        N,W=T.shape; R=len(ad); A=min(R,max(0,round((R+math.log2(W))/2))); h,l=ad[:A],ad[A:]; pos=[]
        for part in (h,l):
            st=len(new)
            for p in range(2**len(part)):
                pb=[(p>>(len(part)-1-k))&1 for k in range(len(part))]
                new.append((lin((1,v),*[(1 if q else -1,f) for q,f in zip(pb,part)]),-sum(pb)))
            pos.append(st)
        info.append((T,A,R,W,pos))
    n,k=bd.step(new,keep); rows=[]; out=[]
    for T,A,R,W,(h0,l0) in info:
        nb=2**(R-A); TT=T.reshape(2**A,nb,W); st=len(rows)
        for b_ in range(nb):
            for w in range(W):
                nzr=np.nonzero(TT[:,b_,w])[0]
                rows.append(((np.concatenate([nzr+h0,[l0+b_]]),np.ones(len(nzr)+1,dtype=np.int64)),-1))
        out.append([{st+b_*W+w:1 for b_ in range(nb)} for w in range(W)])
    n,k=bd.step(rows,k); return out,k
def encode_out(bd,c,regs):         # regs: (bits, valid); output = sum of codes of the valid registers
    new=[];keep=[];meta=[]
    for b,v in regs:
        st=len(new); new+=[(lin((1,b[l]),(-1,b[k_])),0) for k_,l in c.pairs]; ps=[]
        for t in c.par:
            pn,z=parity_neurons([b[x] for x in t]); ps.append((len(new),len(pn),len(t))); new+=pn
        meta.append((st,ps,len(keep))); keep+=b+[v]
    n,k=bd.step(new,keep); new=[];keep=[];meta2=[]
    for (st,ps,ks) in meta:
        b=k[ks:ks+c.L]; v=k[ks+c.L]; sy=[parity_form(lin(*[(1,b[x]) for x in t]),n[a:a+m_]) for t,(a,m_,_) in zip(c.par,ps)]
        s0=len(new)
        for p in range(c.K):
            for q in range(2**c.s):
                qb=[(q>>o)&1 for o in range(c.s)]; new.append((lin((1,v),*[(1 if g else -1,sy[p*c.s+o]) for o,g in enumerate(qb)]),-sum(qb)))
        meta2.append((s0,len(keep))); keep+=b+[n[st+i] for i in range(len(c.pairs))]+[v]
    n,k=bd.step(new,keep); m0=c.L+len(c.pairs)+1
    forms=[lin(*[(1,k[ks+i]) for _,ks in meta2]) for i in range(m0)]+[lin(*[(1,n[s0+i]) for s0,_ in meta2]) for i in range(c.K*2**c.s)]
    bd.step([(f,0) for f in forms],[])
def tobits(v,W): return ((np.asarray(v)[:,None]>>np.arange(W-1,-1,-1))&1).astype(np.int8)
def permutation_net(pi,c):
    bd=B(c.dim); a,va,b,vb=separate(bd,c); T=np.zeros((2**c.L,c.L),np.int8); T[:len(pi)]=tobits(pi,c.L)   # full table, also if m is no power of two
    (oa,ob),k=lookups(bd,[(a,va,T),(b,vb,T)],[va,vb]); encode_out(bd,c,[(oa,k[0]),(ob,k[1])]); return bd.net
def dictionary(bd,X,vb,KB,VB,rng):
    """X: key bit forms, vb: valid form; KB, VB: stored keys and values (0/1 arrays). Returns (value forms, valid form), all zero if absent."""
    m1,r=KB.shape; KB=KB.astype(np.int64); W=VB.shape[1]; R=max(1,math.ceil(math.log2(m1)))
    while True:                    # level 1: linear hash over GF(2) with sum of squared loads <= 4M
        M=rng.integers(0,2,(R,r)); hv=((KB@M.T)&1)@(1<<np.arange(R-1,-1,-1)); ld=np.bincount(hv,minlength=2**R)
        if (ld.astype(np.int64)**2).sum()<=4*m1: break
    ex=np.where(ld>0,np.ceil(np.log2(np.maximum(ld.astype(float)**2,1))).astype(int),-1); Sm=max(int(ex.max()),1)
    order=sorted(np.nonzero(ld)[0],key=lambda q:-ex[q]); off={};p=0
    for q in order: off[q]=p; p+=1<<ex[q]
    R2=max(1,math.ceil(math.log2(p))); sd=r+Sm-1; W1=sd+Sm+R2+1; T1=np.zeros((2**R,W1),np.int8); T2=np.zeros((2**R2,r+W+1),np.int8)
    assert R2<=R+3
    by={}
    for t,q in enumerate(hv): by.setdefault(q,[]).append(t)
    for q,ts in by.items():
        e=ex[q]
        while True:                # level 2: Toeplitz hash, seed stored in the table
            sdv=rng.integers(0,2,sd); H=np.array([[sdv[a+x] for x in range(r)] for a in range(Sm)]); g=(KB[ts]@H.T)&1; g[:,:Sm-e]=0
            ad=g@(1<<np.arange(Sm-1,-1,-1))
            if len(set(ad))==len(ts): break
        assert off[q]%(1<<e)==0
        T1[q]=np.concatenate([sdv,[1 if a>=Sm-e else 0 for a in range(Sm)],tobits([off[q]],R2)[0],[1]])
        for t,x in zip(ts,ad): T2[off[q]+x]=np.concatenate([KB[t],VB[t],[1]])
    new=[];met=[];sel=[list(np.nonzero(M[a])[0]) for a in range(R)]
    for a in range(R):
        s_=[X[u] for u in sel[a]]; pn,z=parity_neurons(s_) if s_ else ([],{}); met.append((len(new),len(pn))); new+=pn
    n,k=bd.step(new,X+[vb]); X,vb=k[:-1],k[-1]; ha=[parity_form(lin(*[(1,X[u]) for u in sel[a]]),n[s0:s0+l0]) for a,(s0,l0) in enumerate(met)]
    (p1,),k=lookups(bd,[(ha,vb,T1)],X); X=k; seed,mask,of,ne=p1[:sd],p1[sd:sd+Sm],p1[sd+Sm:sd+Sm+R2],p1[-1]
    n,k=bd.step([(lin((1,seed[a+x]),(1,X[x]),(1,mask[a])),-2) for a in range(Sm) for x in range(r)],X+of+[ne]); X,of,ne=k[:r],k[r:-1],k[-1]
    new=[];zs=[]
    for a in range(Sm): pn,z=parity_neurons(n[a*r:(a+1)*r]); new+=pn; zs.append(z)
    n,k=bd.step(new,X+of+[ne]+zs); X,of,ne,zs=k[:r],k[r:r+R2],k[r+R2],k[r+R2+1:]
    h2=[parity_form(zs[a],n[a*(r-1):(a+1)*(r-1)]) for a in range(Sm)]
    ad=[lin((1,of[a]),*([(1,h2[a-(R2-Sm)])] if a>=R2-Sm else [])) for a in range(R2)]
    (p2,),k=lookups(bd,[(ad,ne,T2)],X); X=k; ky,val,ok=p2[:r],p2[r:-1],p2[-1]
    n,k=bd.step([(lin((1,ky[u]),(-1,X[u])),0) for u in range(r)]+[(lin((1,X[u]),(-1,ky[u])),0) for u in range(r)],val+[ok])
    mis=lin(*[(1,f) for f in n]); val,ok=k[:-1],k[-1]
    n,_=bd.step([(lin((1,v),(1,ok),(-1,mis)),-1) for v in val]+[(lin((1,ok),(-1,mis)),0)],[])
    return n[:-1],n[-1]
def and_net(edges,c,cout,rng):     # edges: distinct (i<j); output t active iff both inputs of edge t are active
    KB=np.concatenate([tobits([e[0] for e in edges],c.L),tobits([e[1] for e in edges],c.L)],1)
    bd=B(c.dim); a,va,b,vb=separate(bd,c); val,ok=dictionary(bd,a+b,vb,KB,tobits(np.arange(len(edges)),cout.L),rng)
    encode_out(bd,cout,[(val,ok)]); return bd.net
