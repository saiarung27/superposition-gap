from net import *
import time
rng=np.random.default_rng(1)
def encs(c,sets):
    E={}; 
    X=np.zeros((c.dim,len(sets)),np.int64)
    for q,s in enumerate(sets):
        for i in s:
            if i not in E: E[i]=c.enc(i)
            X[:,q]+=E[i]
    return X
def pairs_for(m,full,N=3000):
    if full: return [()]+[(i,) for i in range(m)]+list(itertools.combinations(range(m),2))
    o=[()]+[(int(i),) for i in rng.integers(0,m,300)]
    while len(o)<N:
        i,j=map(int,rng.integers(0,m,2))
        if i!=j: o.append((min(i,j),max(i,j)))
    return o
print("PERMUTATION  L m | width n  n/sqrt(m log m)  depth  avg bits per weight | result")
for L in [4,6,7,10,12,14,16,18]:
    m=2**L; c=Code(L); pi=rng.permutation(m); net=permutation_net(pi,c); full=L<=7; S=pairs_for(m,full); X=encs(c,S)
    ok=np.array_equal(net(X),encs(c,[tuple(int(pi[i]) for i in s) for s in S])); n=net.width()
    r2=np.array_equal(net(net(X)),encs(c,[tuple(int(pi[pi[i]]) for i in s) for s in S]))
    print(L,m,'|',n,round(n/math.sqrt(m*L),2),len(net.layers),round(net.bits()/net.params(),2),'|','exact' if ok else 'FAIL','| applied twice','exact' if r2 else 'FAIL','| all inputs' if full else f'| {len(S)} random inputs','| n<m' if n<m else '',flush=True)
print("2-AND  m m' | ...")
for L,mp in [(4,40),(5,200),(6,500),(7,2048),(10,2**12),(12,2**14),(12,2**16),(14,2**17)]:
    m=2**L; c=Code(L); Es=set()
    while len(Es)<mp:
        i,j=map(int,rng.integers(0,m,2))
        if i!=j: Es.add((min(i,j),max(i,j)))
    Es=list(Es); rng.shuffle(Es); Es=[tuple(map(int,e)) for e in Es]; ix={e:t for t,e in enumerate(Es)}; co=Code(math.ceil(math.log2(mp))); net=and_net(Es,c,co,rng); full=L<=7
    S=pairs_for(m,full,1500)
    if not full: S+=[Es[t] for t in rng.integers(0,mp,1500)]
    Y=np.zeros((co.dim,len(S)),np.int64)
    for q,s in enumerate(S):
        if s in ix: Y[:,q]=co.enc(ix[s])
    ok=np.array_equal(net(encs(c,S)),Y); n=net.width()
    print(m,mp,'|',n,round(n/math.sqrt(mp*math.log2(mp)),2),len(net.layers),round(net.bits()/net.params(),2),'|','exact' if ok else 'FAIL','| all inputs' if full else f'| {len(S)} inputs, half true','| n<m\'' if n<mp else '',flush=True)
