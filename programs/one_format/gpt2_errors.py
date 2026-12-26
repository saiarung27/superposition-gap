"""Does a real language model remove small errors?  GPT-2 small (openai-community/gpt2, model.safetensors), run from its weights.
Text: sampled from the model itself, starting from the end-of-text token (no tokenizer needed).
At one position an error e is added to the state (residual stream) before block l. Measured behind the block, at the same position:
  gain  = size of the change behind the block / size of e,  both in units of the spread of the states at that place
  keep  = share of e itself that is still there (1 = untouched, 0 = removed)
Errors: 'random' direction, or 'real' = towards the state of a random position in another sequence. Sizes r are in units of the spread (rms distance from the mean state).
usage: python3 gpt2_errors.py model.safetensors OUT.csv SEQUENCES LENGTH"""
import sys, time, json, struct, csv, numpy as np, torch
torch.set_num_threads(2); torch.manual_seed(0); t0=time.time()
f=open(sys.argv[1],'rb'); n=struct.unpack('<Q',f.read(8))[0]; H=json.loads(f.read(n)); buf=np.fromfile(sys.argv[1],np.float32,offset=8+n)
W={k:torch.tensor(buf[v['data_offsets'][0]//4:v['data_offsets'][1]//4].reshape(v['shape']).copy()) for k,v in H.items() if k!='__metadata__' and not k.endswith('.attn.bias')}
del buf; L,D,A=12,768,12; N,T=int(sys.argv[3]),int(sys.argv[4])
ln=lambda x,p: (x-x.mean(-1,keepdim=True))/torch.sqrt(x.var(-1,unbiased=False,keepdim=True)+1e-5)*W[p+'.weight']+W[p+'.bias']
lin=lambda x,p: x@W[p+'.weight']+W[p+'.bias']
gelu=lambda x: torch.nn.functional.gelu(x,approximate='tanh')
sp=lambda x: x.view(*x.shape[:-1],A,D//A)
def mlp(x,l): return lin(gelu(lin(ln(x,f'h.{l}.ln_2'),f'h.{l}.mlp.c_fc')),f'h.{l}.mlp.c_proj')
def attn(x,l,own=None):
    """x: clean states. own: states with an error at the reading position only; every position is read on its own, the others stay clean."""
    q,k,v=map(sp,lin(ln(x,f'h.{l}.ln_1'),f'h.{l}.attn.c_attn').split(D,-1)); y=x if own is None else own
    q2,k2,v2=(q,k,v) if own is None else map(sp,lin(ln(y,f'h.{l}.ln_1'),f'h.{l}.attn.c_attn').split(D,-1))
    s=torch.einsum('bthd,bshd->bhts',q2,k)/(D//A)**.5; t=x.shape[1]; i=torch.arange(t)
    s[:,:,i,i]=torch.einsum('bthd,bthd->bht',q2,k2)/(D//A)**.5
    s=s.masked_fill(~torch.tril(torch.ones(t,t,dtype=bool)),-1e9).softmax(-1)
    o=torch.einsum('bhts,bshd->bthd',s,v)+(torch.diagonal(s,dim1=2,dim2=3).permute(0,2,1)[...,None]*(v2-v))
    return lin(o.reshape(*x.shape),f'h.{l}.attn.c_proj')
def block(x,l,own=None):
    y=x if own is None else own; h=y+attn(x,l,own); return h+mlp(h,l)
def logits(ids,last=False):
    x=W['wte.weight'][ids]+W['wpe.weight'][:ids.shape[1]]; X=[x]
    for l in range(L): x=block(x,l); X.append(x)
    x=ln(x,'ln_f'); return (x[:,-1] if last else x)@W['wte.weight'].T,X
with torch.no_grad():
    ids=torch.full((N,1),50256)
    for t in range(T): ids=torch.cat([ids,torch.multinomial(logits(ids,True)[0].softmax(-1),1)],1)
    lg,X=logits(ids); nll=-lg[:,:-1].log_softmax(-1).gather(2,ids[:,1:,None]).mean().item()
    print(f"{N} sequences of {T} tokens, mean loss of the model on its own text {nll:.2f}, {time.time()-t0:.0f}s",flush=True)
    pos=torch.arange(8,T); base=lg[:,pos].log_softmax(-1); out=[]
    spread=[((x[:,pos]-x[:,pos].mean((0,1)))**2).sum(-1).mean().sqrt() for x in X]
    for l in range(1,L):
        for kind in ('random','real'):
            for r in (.01,.03,.1,.3,1.):
                e=torch.randn_like(X[l]) if kind=='random' else X[l][(torch.arange(N)[:,None]+torch.randint(1,N,(N,T+1)))%N,torch.randint(8,T,(N,T+1))]-X[l]
                e=e/e.norm(dim=-1,keepdim=True)*spread[l]*r; y=X[l]+e; d=[]
                y1=block(X[l],l,y); d=(y1-X[l+1])[:,pos]; ee=e[:,pos]
                gain=(d.norm(dim=-1)/spread[l+1])/(ee.norm(dim=-1)/spread[l]); keep=(d*ee).sum(-1)/(ee**2).sum(-1)
                z=y1
                for j in range(l+1,L): z=block(X[j],j,z)
                end=((z-X[L])[:,pos].norm(dim=-1)/spread[L])/r
                lp=(ln(z,'ln_f')[:,pos]@W['wte.weight'].T).log_softmax(-1); kl=(base.exp()*(base-lp)).sum(-1)
                se=lambda a:(a.mean(1).std()/N**.5).item()
                out.append([l,kind,r]+[round(a,5) for a in (gain.median().item(),gain.mean().item(),se(gain),keep.mean().item(),se(keep),end.median().item(),end.mean().item(),se(end),kl.mean().item())])
        print(l,[o[3:] for o in out[-10:] if o[2] in (.03,1.)],f"{time.time()-t0:.0f}s",flush=True)
with open(sys.argv[2],'w') as g:
    w=csv.writer(g); w.writerow("block,error,size,gain_median,gain_mean,gain_se,keep_mean,keep_se,end_gain_median,end_gain_mean,end_gain_se,kl_mean".split(',')); w.writerows(out)
