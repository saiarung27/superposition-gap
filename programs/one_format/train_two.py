"""Can gradient descent find steps that last with TWO active features?  State = sum of the vectors of the active features.
  format : the zero-one format of Theorem L is given and fixed, also the linear map after the ReLUs; training finds the input weights and biases
  free   : format, input weights, biases and linear map are all learned, from random starts (format and linear map shared by two reshufflings)
Two random reshufflings are learned; then steps are run in a row, drawn at random from the two, without repair.
usage: python3 train_two.py KIND M D N V STEPS SEED [C]
How the failures were traced (each switch turns one change on alone; notes/one-format.md has the results):
  INIT=1   units start on the data            repairs units that are never on
  OWN=8    train on the network's own errors  made it worse: lost chains give contradictory examples
  ADV=2    train on worst-direction errors    helps, does not repair pairs
  HARD=N   train on the worst of N cases      no effect
  TIE=1    the units of one number share their input weights, so slopes cancel: no explosion
  STE=1    straight-through gradient          fails: the flat output hides how far off the inner sum is
  INNER=t  train the sum before the flat step to lie within t of its target: repairs it (with TIE=1)
  ETEST=e  random errors up to e in every number before every step of the test chains
"""
import sys, time, torch, itertools
torch.set_num_threads(2); torch.set_flush_denormal(True); leak=0.
act=lambda z: torch.maximum(z,leak*z)
import os
ETEST=float(os.environ.get('ETEST','0'))                                            # size of random errors added to every number before every step of the test chains
INNER=float(os.environ.get('INNER','0'))
STE=int(os.environ.get('STE','0'))
TIE=int(os.environ.get('TIE','0'))
HARD=int(os.environ.get('HARD','0'))
INIT,OWN,ADV=int(os.environ.get('INIT','0')),int(os.environ.get('OWN','0')),int(os.environ.get('ADV','0'))       # the two repairs, each can be switched on alone
NOISE=float(sys.argv[9]) if len(sys.argv)>9 else .03
kind=sys.argv[1]; m,d,n,v,steps,seed=map(int,sys.argv[2:8]); C=int(sys.argv[8]) if len(sys.argv)>8 else 4
g=torch.Generator().manual_seed(seed); torch.manual_seed(seed); perms=[torch.randperm(m,generator=g) for _ in range(2)]; t0=time.time()
if kind=="format":
    P=d//C; assert C*P==d and n==2*v*d
    K=torch.stack([torch.randperm(m,generator=g)%P for _ in range(C)]); idx=K+torch.arange(C)[:,None]*P
    Phi=torch.zeros(m,d); Phi[torch.arange(m).repeat(C),idx.reshape(-1)]=1
    s=torch.tensor([2.,-2.]*v); lead=0                                                # output p = sum of 2v units with signs + - + - ...
    W=[torch.nn.Parameter(torch.randn(n,d)*.5/d**.5) for _ in perms]; b=[torch.nn.Parameter(torch.rand(n)*-v+.5) for _ in perms]
    if TIE:                                                                            # repair 5: the 2v units of one output number share their input weights, so that their slopes can cancel
        W=[torch.nn.Parameter(torch.randn(d,d)/(v*C)**.5) for _ in perms]; b=[torch.nn.Parameter((-(torch.arange(2*v)*.5+.25)).repeat(d)) for _ in perms]
    par=W if STE else W+b; fmt=lambda: Phi
    flat=lambda x,k: (act((x@W[k].T).repeat_interleave(2*v,1)+b[k]).view(len(x),d,2*v)*s).sum(2)
    def through(x,k):                                                                  # repair 6: the step itself is flat, the correction signal passes through it as if it were a straight line
        y=x@W[k].T; return y+(flat(x,k)-y).detach()
    layer=through if STE else flat if TIE else lambda x,k: (act(x@W[k].T+b[k]).view(len(x),d,2*v)*s).sum(2)
else:
    Phi=torch.nn.Parameter(torch.randn(m,d)); R=torch.nn.Parameter(torch.randn(d,n)/n**.5); c=torch.nn.Parameter(torch.zeros(d))
    W=[torch.nn.Parameter(torch.randn(n,d)/d**.5) for _ in perms]; b=[torch.nn.Parameter(-torch.rand(n)) for _ in perms]
    par=[Phi,R,c]+W+b; fmt=lambda: Phi/Phi.norm(dim=1,keepdim=True)*C**.5
    layer=lambda x,k: act(x@W[k].T+b[k])@R.T+c
opt=torch.optim.Adam(par,lr=3e-3); sch=torch.optim.lr_scheduler.LambdaLR(opt,lambda i: min(1,i/200)*(1-i/steps)**1+1e-3)
def sets(B):
    j=torch.randint(m,(B,v)); on=torch.rand(B,v)<.8; on[:,0]=True
    for a in range(1,v):
        for e in range(a): on[:,a]&=j[:,a]!=j[:,e]
    return j,on
state=lambda f,j,on: (f[j]*on[...,None]).sum(1)
if INIT and not (TIE and kind=='format'):                                                                               # repair 1: put the switching point of every unit on a random state
    with torch.no_grad():
        for k in (0,1): j,on=sets(n); x=state(fmt(),j,on); b[k].copy_(-(x*W[k]).sum(1)+.1*torch.rand(n))
for i in range(steps):
    leak=.1*max(0.,1-2*i/steps); f=fmt(); k=i%2; j,on=sets(512)
    if HARD and i>=500:                                                                # repair 4: half of the batch are the worst cases out of HARD random ones, so that rare failures count
        with torch.no_grad():
            j2,on2=sets(HARD); h=(layer(state(f,j2,on2),k)-state(f,perms[k][j2],on2)).abs().max(1).values.topk(256).indices
        j=torch.cat([j2[h],j[:256]]); on=torch.cat([on2[h],on[:256]])
    x=state(f,j,on); y=state(f,perms[k][j],on)
    if OWN and i>=steps//4:                                                            # repair 2: half of the inputs carry the errors that the network itself makes in up to OWN steps
        with torch.no_grad():
            h=256; z=x[:h].clone(); jj=j[:h].clone()
            for _ in range(int(torch.randint(1,OWN+1,(1,)))): kk=int(torch.randint(2,(1,))); z=layer(z,kk); jj=perms[kk][jj]
            c0=state(f,jj,on[:h]); z=c0+(z-c0).clamp(-1,1)
        x=torch.cat([z,x[h:]]); y=torch.cat([state(f,perms[k][jj],on[:h]),y[h:]])
    e=NOISE*torch.randn_like(x)
    if ADV:                                                                            # repair 3: same size of the error, but in the direction that hurts most (found by ADV gradient steps)
        x=x.detach(); y=y.detach() if kind=='format' else y
        for _ in range(ADV):
            e.requires_grad_(True); g1,=torch.autograd.grad(((layer(x+e,k)-y.detach())**2).sum(),e); e=e.detach(); size=e.norm(dim=1,keepdim=True)
            e=size*g1/(g1.norm(dim=1,keepdim=True)+1e-12)
        x=state(f,j,on)
    if INNER:                                                                          # repair 7 (replaces 6): train the sum BEFORE the flat step: it must lie within INNER of the target. True gradient, no flat ground
        z=(x+e.detach())@W[k].T-y; loss=(torch.relu(z.abs()-INNER)**2).sum(1).mean(); opt.zero_grad(); loss.backward(); opt.step(); sch.step(); continue
    E=layer(x+e.detach(),k)-y; loss=(E**2).mean() if STE else (E**2).mean()+4*(E**4).mean()
    if kind=="free":                                                                   # keep features readable
        G=f@f.T/C; G=G-torch.diag(torch.diagonal(G)); loss=loss+.1*(torch.relu(G.abs()-.35)**2).sum()/m
    opt.zero_grad(); loss.backward(); opt.step(); sch.step()
    if i%1000==0 and len(sys.argv)>10: print(i,loss.item(),f'{time.time()-t0:.0f}s',flush=True)
leak=0.
with torch.no_grad():
    f=fmt(); G=f@f.T/C; over=(G-torch.eye(m)*2).max().item()
    def right(x,j,on):                                                                 # the active features must be exactly the ones with the highest reads
        A=torch.zeros(len(x),m); A.scatter_(1,j,on.float()); sc=x@f.T/C; q=on.sum(1)
        top=torch.where(A>0,sc,torch.full_like(sc,9.)).min(1).values; rest=torch.where(A>0,torch.full_like(sc,-9.),sc).max(1).values
        return top>rest
    exact=lambda x,j,on: (x-state(f,j,on)).abs().max(1).values<.25                    # strict: every number of the state is right
    j,on=sets(2000); x=state(f,j,on); out=[]
    for t in range(1,1001):
        k=int(torch.randint(2,(1,),generator=g)); x=layer(x+ETEST*(2*torch.rand_like(x)-1),k); j=perms[k][j]
        if t in (1,3,10,30,100,1000): q=exact(x,j,on); out.append(f"{t}:{q[on.sum(1)==1].float().mean():.4f},{q[on.sum(1)==2].float().mean():.4f}/{(x-state(f,j,on)).abs().max():.3f}")
    cert=max((W[k]@f.T-f[perms[k]].T).abs().max().item() for k in (0,1)) if TIE else 9.       # below 0.125 for every feature: exact for EVERY set of at most two
    # one step on every set of at most two features
    J=torch.combinations(torch.arange(m)); 
    if len(J)>600000: J=J[torch.randperm(len(J))[:600000]]
    worst=0.
    if v==2:
        for k in range(2):
            for q in J.split(8192): worst=max(worst,(layer(f[q].sum(1),k)-f[perms[k][q]].sum(1)).abs().max().item())
def ratio(nv,B=2000):                                                                  # worst-direction error of the training size: size after the step / size before
    r=[]
    for k in (0,1):
        with torch.no_grad(): ff=fmt().detach(); j=torch.stack([torch.randperm(m)[:v] for _ in range(B)]); on=torch.zeros(B,v,dtype=bool); on[:,:nv]=True; x=state(ff,j,on); y=state(ff,perms[k][j],on); e=NOISE*torch.randn_like(x); size=e.norm(dim=1,keepdim=True)
        for _ in range(10):
            e.requires_grad_(True); g1,=torch.autograd.grad(((layer(x+e,k)-y)**2).sum(),e); e=size*g1/(g1.norm(dim=1,keepdim=True)+1e-12)
        with torch.no_grad(): r.append((layer(x+e,k)-y).norm(dim=1)/size[:,0])
    r=torch.cat(r).sort().values; return f"{r[len(r)//2]:.2f}/{r[-1]:.2f}"
print(f"largest deviation of the inner sum over all features {cert:.3f} ({'exact for every pair' if cert<.125 else 'no certificate'}) test errors {ETEST} | INIT={INIT} OWN={OWN} ADV={ADV} HARD={HARD} TIE={TIE} STE={STE} INNER={INNER} noise={NOISE} {kind} m={m} d={d} n={n} ({n/m:.2f} m) v={v} seed={seed} training steps={steps} loss={loss.item():.2e} largest overlap={over:.2f} | after t steps, share with EVERY number right (one active, two active) / largest error: "+"  ".join(out)+f" | one step on {len(J)} pairs: largest error {worst:.3f} | {time.time()-t0:.0f}s",flush=True)
