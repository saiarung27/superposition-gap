"""Why does a trained chain with two active features break?  Trains as train_two.py, then looks inside the step.
usage: python3 diagnose.py KIND M D N V STEPS SEED C NOISE   (same switches as train_two.py)"""
import sys, torch
src=open('train_two.py').read().split("leak=0.\nwith torch.no_grad():")[0]
exec(src); leak=0.
f=fmt().detach(); J=torch.combinations(torch.arange(m)); k=0
with torch.no_grad():
    single=(layer(f,k)-f[perms[k]]).abs(); E=torch.cat([(layer(f[q].sum(1),k)-f[perms[k][q]].sum(1)).abs() for q in J.split(4096)])
    print(f"{kind} n={n} noise={NOISE} loss={loss.item():.2e}")
    print('   units that are never on, in all:',int((torch.cat([(f[q].sum(1)@W[k].T+b[k]>0).float().mean(0)[None] for q in J.split(4096)]).max(0).values==0).sum()),'of',n); w=E.max(0).values; print("2. worst error of each output number over all pairs: sorted",[round(a,2) for a in w.sort().values[::max(1,d//12)].tolist()])
    print("   output numbers with an error above 0.25:",int((w>.25).sum()),"of",d,"| pairs with such an error:",f"{(E.max(1).values>.25).float().mean():.4f}","| single features:",int((single.max(1).values>.25).sum()),"of",m)
    if kind=="format":
        on=torch.stack([(f[q].sum(1)@W[k].T+b[k]>0).float().mean(0) for q in J.split(4096)]).mean(0).view(d,2*v)
        bad=w>.25; print("   units that are never on: at good numbers",int((on[~bad]==0).sum()),"of",on[~bad].numel(),"| at bad numbers",int((on[bad]==0).sum()),"of",on[bad].numel())
# 3. growth of a small error: Jacobian at clean states, in the output numbers
q=J[torch.randperm(len(J))[:64]]; x=f[q].sum(1)
def jac(x0): return torch.autograd.functional.jacobian(lambda z: layer(z[None],k)[0],x0).detach()
Js=[jac(a) for a in x]; print("3. size of the Jacobian at clean states: largest factor",f"{sum(torch.linalg.matrix_norm(a,2).item() for a in Js)/64:.2f}","| typical factor for a random error",f"{sum(a.norm().item() for a in Js)/64/d**.5:.2f}")
with torch.no_grad():
    for r in (.01,.03,.1,.3,1.):
        e=torch.randn_like(x)*r; print(f"   random error {r} in every number -> {(layer(x+e,k)-layer(x,k)).pow(2).mean().sqrt():.3f}",end="")
    print()
    # 4. a real chain: what does the error look like when it breaks
    j,on2=sets(4000); x=state(f,j,on2)
    for t in range(1,13):
        k2=int(torch.randint(2,(1,),generator=g)); x=layer(x,k2); j=perms[k2][j]; D=(x-state(f,j,on2)).abs(); r=D.max(1).values.sort().values
        print(f"   step {t}: error of the median chain {r[2000]:.3f}, 99% {r[3960]:.3f}, worst {r[-1]:.3f}")
