"""Runs long programs with one ReLU layer per step in one fixed format (Theorems L and M), from the actual floating-point state, with errors added
before every step. The state is the sum of the vectors of the active features. Every weight matrix is found once per layer from its gates alone.
usage: python3 programs.py perm|gates M C P V LAYERS SETS EPS SEED"""
import sys, time, numpy as np, torch
torch.set_num_threads(1)
kind=sys.argv[1]; m,C,P,v,T,B=map(int,sys.argv[2:8]); eps=float(sys.argv[8]); seed=int(sys.argv[9])
g=torch.Generator().manual_seed(seed); rng=np.random.default_rng(seed)
K=torch.stack([torch.randperm(m,generator=g)%P for _ in range(C)]); d=C*P; idx=K+torch.arange(C)[:,None]*P
Phi=torch.zeros(d,m); Phi[idx.reshape(-1),torch.arange(m).repeat(C)]=1
def values(W): return sum(W[:,idx[c]] for c in range(C))
def fit(T,lim,iters=1500,lr=0.01):
    """weights W with |sum of W over the keys of j - T[:,j]| <= lim for every feature j"""
    W=(T@Phi.T)/C; W-=(T.sum(1,keepdim=True)*C/m)/C; M=torch.zeros_like(W); S=torch.zeros_like(W)
    for t in range(1,iters+1):
        E=values(W)-T; R=torch.sign(E)*(E.abs()-lim).clamp(min=0)
        if E.abs().max()<=lim+1e-5: return W,float(E.abs().max())
        G=torch.zeros_like(W)
        for c in range(C): G.index_add_(1,idx[c],R)
        M=0.9*M+0.1*G; S=0.99*S+0.01*G*G
        W-=lr*(1-.9*t/iters)*(M/(1-0.9**t))/((S/(1-0.99**t)).sqrt()+1e-8)
    return None,float(E.abs().max())
relu=lambda z:z.clamp(min=0)
def ramp(y,t,h): return (relu(y-(t-.5-h))-relu(y-(t-.5+h)))/(2*h)      # 0 up to t-1/2-h, 1 from t-1/2+h: two ReLU units
h=.05; slack=(float(sys.argv[10]) if len(sys.argv)>10 else .02); lim=(0.5-h-slack)/v
TYPES=("and","or","xor","andnot","copy")
def layer_gates():
    """2-input gates: every feature is an input of exactly two gates; a pair (x,y) feeds two gates"""
    # two features that meet in a gate meet again in the next layer, so that both inputs of a gate are often active
    x,y=pairs[:,0],pairs[:,1]; S=np.empty((m,2),int); ty=np.empty(m,int); o=pairs[rng.permutation(m//2)]; f=rng.integers(0,2,m//2); r=np.arange(m//2)
    k1,k2=o[r,f],o[r,1-f]; S[k1]=S[k2]=np.stack([x,y],1); c=rng.integers(0,4,m//2)
    a=np.array([1,2,3,4])[c]; b=np.array([0,4,4,4])[c]                 # (or,and) (xor,y) (x and not y, y) (x,y)
    ty[k1]=a; ty[k2]=b; swap=(b==4); S[k2[swap]]=S[k2[swap]][:,::-1]
    return S,ty
def truth(S,ty,A):                                                     # A: B x m booleans
    a,b=A[:,S[:,0]],A[:,S[:,1]]; return np.where(ty==0,a&b,np.where(ty==1,a|b,np.where(ty==2,a^b,np.where(ty==3,a&~b,a))))
def fit_layer(S,ty):
    W=[]
    for t in range(5):
        k=torch.tensor(np.flatnonzero(ty==t)); Tg=torch.zeros(d,m)
        for i,s in ((0,1.),(1,-1. if t==3 else 0. if t==4 else 1.)):
            if s==0: continue
            H=torch.zeros(d,m); inp=torch.tensor(S[:,i])[k]
            for c in range(C): H[idx[c][k],inp]=1                      # the set of inputs, not counted twice
            Tg+=s*H
        w,e=fit(Tg,lim); worst.append(e)
        if w is None: sys.exit(f"no weights for {TYPES[t]}, largest error {e}")
        W.append(w)
    return W
def step_gates(W,x):
    y=[x@w.T for w in W]
    return ramp(y[0],2,h)+ramp(y[1],1,h)+(ramp(y[2],1,h)-ramp(y[2],2,h))+ramp(y[3],1,h)+ramp(y[4],1,h)
over=0
for j in range(m): o=(K==K[:,j:j+1]).sum(0); o[j]=0; over=max(over,int(o.max()))                # most keys that two features share
thr=(1+over/C)/2 if kind=='perm' else .7
worst=[]; t0=time.time(); units=(2*v if kind=="perm" else 12)*d
A=np.zeros((B,m),bool)
pairs=rng.permutation(m).reshape(-1,2)
for i in range(B):                                                     # half of the sets: two features that meet; other half: any features
    A[i,pairs[rng.integers(m//2)] if v>1 and i%2 else rng.choice(m,rng.integers(1,v+1),replace=False)]=True
x=torch.tensor(A,dtype=torch.float32)@Phi.T; wrong=0; checked=0; far=0.; alive=np.ones(B,bool); L=5 if kind=="perm" else 5; lay=[]
for i in range(L):                                                     # five different layers, used in random order
    if kind=="perm":
        pi=rng.permutation(m); w,e=fit(Phi[:,torch.tensor(pi)],lim); worst.append(e)
        if w is None: sys.exit(f"no weights, largest error {e}")
        lay.append((pi,w))
    else: S,ty=layer_gates(); lay.append((S,ty,fit_layer(S,ty)))
act=0
for t in range(T):
    l=lay[rng.integers(L)]; x=x+eps*(2*torch.rand(x.shape,generator=g)-1)
    if kind=="perm": A2=np.zeros_like(A); A2[:,l[0]]=A; y=x@l[1].T; x=sum(ramp(y,s,h) for s in range(1,v+1))
    else: A2=truth(l[0],l[1],A); x=step_gates(l[2],x)
    A=A2; alive&=A.sum(1)<=v; act+=int((A[alive].sum(1)>0).sum())
    read=(x@Phi/C).numpy(); bad=((read>thr)!=A).any(1)&alive; wrong+=int(bad.sum()); checked+=int(alive.sum())
    
    if alive.any(): far=max(far,float((x-torch.tensor(A,dtype=torch.float32)@Phi.T).abs().sum(1)[torch.tensor(alive)].max())/C)
print(f"{kind} m={m} d={d} units per layer={units} ({units/m:.2f} m) v={v} layers={T} noise={eps}: {checked} states checked ({act} not empty), {wrong} read wrongly (threshold {thr:.3f}, two features share at most {over} of {C} keys), "
      f"largest distance to the exact state {far:.3f} C, largest certificate error {max(worst):.3f} (limit {0.5/v:.3f}), {time.time()-t0:.0f}s",flush=True)
