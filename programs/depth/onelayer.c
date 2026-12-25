// Stacked computation in superposition with ONE layer per step (experiment, not a proof).
// Code: feature j lights s distinct random positions P_j of [n]. The state for an active set A is
// the 0/1 vector on the union of P_j, j in A (the same format before and after every step).
// One step for a permutation pi: unit i computes step(sum_p M[i][p] x_p - s), where
// M[i][p] = #{j : i in P_pi(j) and p in P_j} and step(z) = relu(z+1) - relu(z) (two ReLUs, one layer).
// A unit of an active image always gets at least s. A trial fails if, after any step, the state is not
// exactly the union of P_pi(j) over the active j, or if the readout "j is active iff all of P_j is lit"
// is not exactly the active set (checked before every step and after the last one).
// pi is a fresh uniform random permutation in every step; only its values on features that receive
// input are drawn (as distinct uniform values), which has the same distribution.
// usage: onelayer m n s v steps trials seed maxfail   -> prints: trials_done fails readout_fails state_fails
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint64_t S[4];
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t nx(void){uint64_t r=rotl(S[1]*5,7)*9,t=S[1]<<17;S[2]^=S[0];S[3]^=S[1];S[1]^=S[2];S[0]^=S[3];S[2]^=t;S[3]=rotl(S[3],45);return r;}
static void seed(uint64_t z){for(int i=0;i<4;i++){z+=0x9e3779b97f4a7c15ULL;uint64_t x=z;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;S[i]=x^(x>>31);}}
static inline uint32_t R(uint32_t n){return (uint32_t)(((__uint128_t)nx()*n)>>64);}
int main(int ac,char**av){
  if(ac<9){fprintf(stderr,"usage\n");return 2;}
  int m=atoi(av[1]),n=atoi(av[2]),s=atoi(av[3]),v=atoi(av[4]),K=atoi(av[5]),T=atoi(av[6]);
  uint64_t sd=strtoull(av[7],0,10);int maxfail=atoi(av[8]);
  if(s<1||s>250||s>n||v<1||v>8){fprintf(stderr,"bad args\n");return 2;}
  seed(sd);int dump=getenv("DUMP")!=0;
  uint32_t*P=malloc(4*(size_t)m*s);
  for(int j=0;j<m;j++)for(int t=0;t<s;t++){uint32_t y;int d;do{y=R(n);d=0;for(int q=0;q<t;q++)d|=P[(size_t)j*s+q]==y;}while(d);P[(size_t)j*s+t]=y;}
  if(dump){printf("CODE %d %d %d\n",m,n,s);for(int j=0;j<m;j++){for(int t=0;t<s;t++)printf("%u ",P[(size_t)j*s+t]);printf("\n");}}
  uint32_t*ip=calloc(n+1,4),*il=malloc(4*(size_t)m*s);
  for(size_t e=0;e<(size_t)m*s;e++)ip[P[e]+1]++;
  for(int i=0;i<n;i++)ip[i+1]+=ip[i];
  uint32_t*fill=malloc(4*(size_t)n);memcpy(fill,ip,4*(size_t)n);
  for(int j=0;j<m;j++)for(int t=0;t<s;t++)il[fill[P[(size_t)j*s+t]]++]=j;
  uint8_t*hit=calloc(m,1);uint32_t*touch=malloc(4*(size_t)m),*img=malloc(4*(size_t)m),*used=calloc(m,4);
  uint32_t*cnt=calloc(n,4),*cl=malloc(4*(size_t)n),*litl=malloc(4*(size_t)n),*onl=malloc(4*(size_t)n);
  uint8_t*tgt=calloc(n,1);uint32_t gen=0;
  int done=0,fails=0,rf=0,sf=0;
  for(int tr=0;tr<T;tr++){
    int A[8];for(int i=0;i<v;i++){int d;do{A[i]=R(m);d=0;for(int q=0;q<i;q++)d|=A[q]==A[i];}while(d);}
    int nl=0;for(int i=0;i<v;i++)for(int t=0;t<s;t++){uint32_t p=P[(size_t)A[i]*s+t];if(!tgt[p]){tgt[p]=1;litl[nl++]=p;}}
    for(int i=0;i<nl;i++)tgt[litl[i]]=0;
    int bad=0;
    for(int st=0;st<=K&&!bad;st++){
      // hits of every feature from the lit positions
      int nt=0;for(int i=0;i<nl;i++){uint32_t p=litl[i];for(uint32_t q=ip[p];q<ip[p+1];q++){uint32_t j=il[q];if(!hit[j])touch[nt++]=j;hit[j]++;}}
      if(dump){printf("STEP %d A",st);for(int i=0;i<v;i++)printf(" %d",A[i]);printf("\nLIT");for(int i=0;i<nl;i++)printf(" %u",litl[i]);printf("\nHIT");for(int q=0;q<nt;q++)printf(" %u:%d",touch[q],hit[touch[q]]);printf("\n");}
      // readout: exactly the active features have all s positions lit
      for(int q=0;q<nt;q++){uint32_t j=touch[q];if(hit[j]==s){int in=0;for(int i=0;i<v;i++)in|=(uint32_t)A[i]==j;if(!in){bad=1;rf++;break;}}}
      if(!bad&&st<K){
        gen++;for(int q=0;q<nt;q++){uint32_t j=touch[q],y;do{y=R(m);}while(used[y]==gen);used[y]=gen;img[j]=y;}
        int nc=0;for(int q=0;q<nt;q++){uint32_t j=touch[q];uint32_t*pp=P+(size_t)img[j]*s;for(int t=0;t<s;t++){uint32_t i=pp[t];if(!cnt[i])cl[nc++]=i;cnt[i]+=hit[j];}}
        if(dump){printf("IMG");for(int q=0;q<nt;q++)printf(" %u:%u",touch[q],img[touch[q]]);printf("\n");}
        int ntg=0;for(int i=0;i<v;i++){A[i]=img[A[i]];for(int t=0;t<s;t++){uint32_t p=P[(size_t)A[i]*s+t];if(!tgt[p]){tgt[p]=1;ntg++;}}}
        int non=0,extra=0;for(int q=0;q<nc;q++){uint32_t i=cl[q];if(cnt[i]>=(uint32_t)s){onl[non++]=i;if(!tgt[i])extra=1;}cnt[i]=0;}
        int on_t=0;for(int q=0;q<non;q++)on_t+=tgt[onl[q]];
        if(dump){printf("ON");for(int q=0;q<non;q++)printf(" %u",onl[q]);printf("\nVERDICT %d\n",(extra||on_t!=ntg));}
        if(extra||on_t!=ntg){bad=1;sf++;}
        for(int q=0;q<nc;q++)tgt[cl[q]]=0;
        for(int i=0;i<v;i++)for(int t=0;t<s;t++)tgt[P[(size_t)A[i]*s+t]]=0;
        memcpy(litl,onl,4*(size_t)non);nl=non;
      }
      for(int q=0;q<nt;q++)hit[touch[q]]=0;
    }
    if(dump)printf("TRIAL %d\n",bad);
    done++;fails+=bad;if(fails>=maxfail)break;
  }
  printf("%d %d %d %d\n",done,fails,rf,sf);return 0;}
