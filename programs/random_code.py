"""Prescribed random codes. Feature k has one uniformly random position in each of w blocks of size q (weight w, dimension wq).
The network must map code(i)+code(j) to code'(pi(i))+code'(pi(j)), where code and code' are drawn at random and NOT chosen by us."""
from net import *
from collections import deque
def cuckoo(cells):                 # cells[k] = allowed cells of feature k; matching with capacity 1 (Hopcroft-Karp)
    m=len(cells); nc=max(map(max,cells))+1
    g=sp.csr_matrix((np.ones(m*len(cells[0]),np.int8),(np.repeat(np.arange(m),len(cells[0])),np.array(cells).ravel())),shape=(m,nc))
    from scipy.sparse.csgraph import maximum_bipartite_matching as mbm
    r=mbm(g,perm_type='column'); return r
def candidates(bd,P,extra,q,h=3):   # P: m x w input positions; extra: payload bits per feature. Returns [(accepted, payload forms)]
    m,w=P.shape; lq=math.ceil(math.log2(q)); G=1
    while q*G<2*m: G*=2
    assert G<=q and 2**lq==q
    cells=[[t*q*G+P[k,2*t]*G+P[k,2*t+1]%G for t in range(h)] for k in range(m)]; a=cuckoo(cells)
    if not (a>=0).all(): raise ValueError('this code fails (P2): no assignment exists; the theorem excludes it, draw another code')
    pay=np.concatenate([tobits(P.ravel(),lq).reshape(m,-1),extra,np.ones((m,1),np.int8)],1); W=pay.shape[1]; ne_=extra.shape[1]
    X=lambda B_,p:B_*q+p
    x=[{i:1} for i in range(w*q)]
    n,k=bd.step([(f,-1) for f in x],x)                                   # n = [x=2]
    new=[]
    for b in range(w):
        for p in range(q):                                              # first active position of the block
            c={**{len(x)+X(b,r):-1 for r in range(p)}, len(x)+X(b,p):1, X(b,p):-1}; new.append((c,0))
    f,x=bd.step(new,k); s=[lin((1,x[i]),(-1,f[i])) for i in range(w*q)]
    f2,k=bd.step([(lin((1,s[i]),(-1,f[i])),0) for i in range(w*q)],f+s); fo,so=k[:w*q],k[w*q:]     # f2: second position, unless equal to the first
    regs={'f':fo,'s':f2}
    bitsof=lambda one,b:[lin(*[(1,one[X(b,p)]) for p in range(q) if (p>>(lq-1-e))&1]) for e in range(lq)]
    FB=[bitsof(fo,b) for b in range(w)]; SB=[bitsof(so,b) for b in range(w)]
    VF=lin(*[(1,fo[p]) for p in range(q)]); VS=lin(*[(1,so[p]) for p in range(q)])
    rows=[];combos=[]
    for t in range(h):
        T=np.zeros((q,G,W),np.int8); ks=np.nonzero((a>=t*q*G)&(a<(t+1)*q*G))[0]; T[P[ks,2*t],P[ks,2*t+1]%G]=pay[ks]
        for u in 'fs':
            for v in 'fs':
                st=len(rows)
                for g in range(G):
                    col=[X(2*t+1,p) for p in range(g,q,G)]
                    for z in range(W):
                        d={}
                        for p in np.nonzero(T[:,g,z])[0]:
                            for kk,vv in regs[u][X(2*t,p)].items(): d[kk]=d.get(kk,0)+vv
                        for c_ in col:
                            for kk,vv in regs[v][c_].items(): d[kk]=d.get(kk,0)+vv
                        rows.append((d,-1))
                combos.append((t,u,v,st))
    n,k=bd.step(rows,[z for b in range(w) for z in FB[b]+SB[b]]+[VF,VS])
    FB=[k[2*lq*b:2*lq*b+lq] for b in range(w)]; SB=[k[2*lq*b+lq:2*lq*(b+1)] for b in range(w)]; VF,VS=k[-2:]
    new=[];keep=[];meta=[]
    for t,u,v,st in combos:                                             # compare the stored key with what was seen
        o=[{st+g*W+z:1 for g in range(G)} for z in range(W)]; mt=[]
        for b in range(w):
            need='f' if (b==2*t and u=='f') or (b==2*t+1 and v=='f') else 's' if b in(2*t,2*t+1) else 'fs'
            for r_ in need:
                R=FB[b] if r_=='f' else SB[b]; mt.append((b,r_,len(new)))
                new+=[(lin((1,o[b*lq+e]),(-1,R[e])),0) for e in range(lq)]+[(lin((1,R[e]),(-1,o[b*lq+e])),0) for e in range(lq)]
        meta.append((mt,len(keep))); keep+=o[w*lq:]
    keep+=[VF,VS]; n,k=bd.step(new,keep); new=[];m2=[]; VF,VS=k[-2:]
    for mt,ks in meta:
        s0=len(new); 
        for b,r_,z in mt: new.append((lin((1,VF if r_=='f' else VS),*[(-1,n[z+e]) for e in range(2*lq)]),0))
        m2.append((s0,[b for b,_,_ in mt]))
    n,k=bd.step(new,k[:-2]); new=[];m3=[]
    for (s0,bs) in m2:                                                  # OR of the two matches per block
        new_=[]; 
        for b in range(w): 
            idx=[s0+i for i,b_ in enumerate(bs) if b_==b]; new_.append(lin(*[(1,n[i]) for i in idx]))
        m3.append(len(new)); new+=[(z,-1) for z in new_]+[(z,0) for z in new_]
    n,k=bd.step(new,k); new=[];st4=[]
    for q0,(mt,ks) in zip(m3,meta):
        okf=lin(*[(1,n[q0+w+b]) for b in range(w)],*[(-1,n[q0+b]) for b in range(w)],(1,k[ks+ne_])); st4.append(len(new)); new.append((okf,-w))
    ok,k=bd.step(new,k); return [(ok[c_],k[ks:ks+ne_]) for c_,(mt,ks) in enumerate(meta)]
def write_blocks(bd,cand,w,q):      # one-hot blocks from position bits, summed over the accepted candidates
    lq=int(math.log2(q)); new=[]
    for ok,pb_ in cand:
        for b in range(w):
            for p in range(q):
                pb=[(p>>(lq-1-e))&1 for e in range(lq)]; new.append((lin((1,ok),*[(1 if g else -1,pb_[b*lq+e]) for e,g in enumerate(pb)]),-sum(pb)))
    n,_=bd.step(new,[]); bd.step([(lin(*[(1,n[c_*w*q+i]) for c_ in range(len(cand))]),0) for i in range(w*q)],[])
def rc_net(P,PO,pi,q):              # permutation, output code PO
    m,w=P.shape; bd=B(w*q); lq=int(math.log2(q)); write_blocks(bd,candidates(bd,P,tobits(PO[pi].ravel(),lq).reshape(m,-1),q),w,q); return bd.net
def rc_and(P,edges,PO,q,qo,rng):    # 2-AND, output code PO with blocks of size qo
    m,w=P.shape; wo=PO.shape[1]; L=max(1,math.ceil(math.log2(m))); bd=B(w*q); cand=candidates(bd,P,tobits(np.arange(m),L),q); N=len(cand)
    acc=[a for a,_ in cand]; n,k=bd.step([(lin((1,acc[c]),*[(-1,acc[d]) for d in range(c)]),0) for c in range(N)],acc+[z for _,f in cand for z in f])
    fst=n; oth=[lin((1,k[c]),(-1,n[c])) for c in range(N)]; pay=[k[N+c*L:N+(c+1)*L] for c in range(N)]
    new=[(lin((1,r[c]),(1,pay[c][e])),-1) for r in (fst,oth) for c in range(N) for e in range(L)]
    n,k=bd.step(new,[lin(*[(1,z) for z in oth])]); X=[lin(*[(1,n[o*N*L+c*L+e]) for c in range(N)]) for o in range(2) for e in range(L)]
    I=np.array([e[0] for e in edges]);J=np.array([e[1] for e in edges]); KB=np.concatenate([np.concatenate([tobits(I,L),tobits(J,L)],1),np.concatenate([tobits(J,L),tobits(I,L)],1)])
    V=tobits(PO.ravel(),int(math.log2(qo))).reshape(len(edges),-1); val,ok=dictionary(bd,X,k[0],KB,np.concatenate([V,V]),rng)
    write_blocks(bd,[(ok,val)],wo,qo); return bd.net
def enc(Pm,q,sets):
    w=Pm.shape[1]; Z=np.zeros((w*q,len(sets)),np.int64)
    for c,s in enumerate(sets):
        for i in s: Z[np.arange(w)*q+Pm[i],c]+=1
    return Z
def sets_for(m,rng,limit=9000):
    if m*m/2<limit: return [()]+[(i,) for i in range(m)]+list(itertools.combinations(range(m),2)),True
    return [()]+[(int(i),) for i in rng.integers(0,m,800)]+[tuple(map(int,rng.choice(m,2,replace=False))) for _ in range(4000)],False
def wrong(net,X,Y): return sum(int((net(X[:,z:z+500])!=Y[:,z:z+500]).any(0).sum()) for z in range(0,X.shape[1],500))
if __name__=="__main__":
    rng=np.random.default_rng(3); w=8
    print("permutation, random codes")
    for m,q in [(64,32),(128,64),(1024,128),(4096,256),(8192,512)]:
        P=rng.integers(0,q,(m,w)); PO=rng.integers(0,q,(m,w)); pi=rng.permutation(m); S,full=sets_for(m,rng)
        for name,Q in (("output code independent",PO),("output code = input code",P)):
            net=rc_net(P,Q,pi,q); bad=wrong(net,enc(P,q,S),enc(Q,q,[tuple(int(pi[i]) for i in s) for s in S]))
            print(f"m={m} q={q} width={net.width()} depth={len(net.layers)} {name}: wrong {bad}/{len(S)}",'(all inputs)' if full else '(random inputs)',flush=True)
    print("2-AND, random codes")
    for m,mp,q,qo in [(64,300,32,32),(128,1000,64,64),(1024,4096,128,128),(4096,8192,256,256)]:
        P=rng.integers(0,q,(m,w)); PO=rng.integers(0,qo,(mp,w)); E=set()
        while len(E)<mp:
            i,j=map(int,rng.integers(0,m,2))
            if i!=j: E.add((min(i,j),max(i,j)))
        E=sorted(E); E=[E[i] for i in rng.permutation(mp)]; ix={e:t for t,e in enumerate(E)}; S,full=sets_for(m,rng)
        if not full: S+=[E[int(t)] for t in rng.integers(0,mp,2000)]
        net=rc_and(P,E,PO,q,qo,rng); T=[(ix[tuple(sorted(s))],) if tuple(sorted(s)) in ix else () for s in S]
        print(f"m={m} m'={mp} width={net.width()} depth={len(net.layers)}: wrong {wrong(net,enc(P,q,S),enc(PO,qo,T))}/{len(S)}, {sum(map(len,T))} true",'(all inputs)' if full else '(random + true inputs)',flush=True)
