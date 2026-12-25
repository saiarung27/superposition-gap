"""sim_dump.c is sim.c plus a dump of its codes, memory and answers. This script rebuilds each network from the dump
as explicit ReLU layers and compares the full list of features read, trial by trial. Expected: 0 disagreements."""
import subprocess,os,numpy as np
HERE=os.path.dirname(os.path.abspath(__file__))
subprocess.run(["gcc","-O2","-march=native","-o","/tmp/practical_size_dump",HERE+"/sim_dump.c","-lm"],check=True)
relu=lambda x:np.maximum(x,0)
tot=dis=0
for kind,mode,sg,s in (("sgn",2,1,13),("new",2,0,13),("exact",3,0,0)):
  for v,n in ((1,320),(2,560),(3,840)):
    t=d=f=0
    for sd in range(1,9):
        m,L,K,T=1024,40,5,200
        subprocess.run(["/tmp/practical_size_dump",*map(str,[m,n,L,s,K,T,sd,mode,sg,v])],env={**os.environ,"SIM_DUMP":"/tmp/d.txt"},capture_output=True,check=True)
        ln=open("/tmp/d.txt").read().split("\n"); w=float(ln[0])
        C=np.zeros((m,n)); H=np.zeros((m,n)); M=np.zeros((n,n))
        for k in range(m):
            for x in map(int,ln[1+2*k].split()): C[k,abs(x)-1]=1 if x>0 else -1
            H[k,list(map(int,ln[2+2*k].split()))]=1
        for i in range(n): M[i,list(map(int,ln[1+2*m+i].split()))]=1
        # the memory must equal the one rebuilt from s chosen + positions: every column must light >= min(s,#plus) of its own +1 positions
        N=np.abs(C).sum(1); W1=np.vstack([M,M]); b=np.r_[np.full(n,-(K-1)),np.full(n,-K)]
        for q in ln[1+2*m+n:]:
            if not q.startswith("T"): continue
            A,R=q[1:].split("|"); A=list(map(int,A.split())); R=sorted(map(int,R.split()))
            h=relu(W1@H[A].sum(0)+b); y=relu(w*(h[:n]-h[n:]))
            r=np.flatnonzero((2*(C@y)>=N-1e-6)&(N>0)).tolist(); t+=1; d+=r!=R; f+=r!=sorted(A)
    print(kind,"v",v,"trials",t,"disagreements",d,"failures",f)
