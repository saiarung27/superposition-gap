
// one-step network: input code -> associative memory -> output, threshold readout over ALL m features
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
static uint64_t S[4];
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t nx(){uint64_t r=rotl(S[1]*5,7)*9,t=S[1]<<17;S[2]^=S[0];S[3]^=S[1];S[1]^=S[2];S[0]^=S[3];S[2]^=t;S[3]=rotl(S[3],45);return r;}
static void seed(uint64_t z){for(int i=0;i<4;i++){z+=0x9e3779b97f4a7c15ULL;uint64_t x=z;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;S[i]=x^(x>>31);}}
static inline double U(){return (nx()>>11)*0x1.0p-53;}
static inline uint32_t R(uint32_t n){return (uint32_t)(((__uint128_t)nx()*n)>>64);}
static int cmp16(const void*a,const void*b){return (int)*(uint16_t*)a-(int)*(uint16_t*)b;}
// Bernoulli(p) subset of [n] by geometric skips
static int bern(int n,double lq,uint16_t*o){int c=0;double x=-1;for(;;){x+=1+floor(log(1-U())/lq);if(x>=n)break;o[c++]=(uint16_t)x;}return c;}
int main(int ac,char**av){
  int m=atoi(av[1]),n=atoi(av[2]);double L=atof(av[3]);int s=atoi(av[4]);double K=atof(av[5]);int trials=atoi(av[6]);uint64_t sd=atoll(av[7]);int mode=atoi(av[8]); int sgn=atoi(av[9]);
  // mode 0: input code with exactly K ones, one ReLU per memory unit. mode 1: Bernoulli input, step made of two ReLUs (as proved)
  // sgn 1: output code entries 0,+1,-1. s<=0: light every (+1) position
  seed(sd); int cap=(int)(L+12*sqrt(L)+20), hc=(int)(K+12*sqrt(K)+20);
  uint32_t *cp=malloc(4*(size_t)(m+1)),*hp=malloc(4*(size_t)(m+1));
  uint16_t*cs=malloc(2*(size_t)m*cap),*hs=malloc(2*(size_t)m*hc);uint8_t*sg=malloc((size_t)m*cap);
  size_t a=0,b=0;double lqc=log1p(-L/n),lqh=log1p(-K/n);int u=0,hmin=1<<30,zero=0;
  for(int j=0;j<m;j++){cp[j]=a;int c=bern(n,lqc,cs+a);for(int i=0;i<c;i++)sg[a+i]=sgn?(nx()>>63):1;a+=c;if(c>u)u=c;
    int pl=0;for(int i=0;i<c;i++)pl+=sg[cp[j]+i];if(!pl)zero++;
    hp[j]=b;if(mode==1){int h=bern(n,lqh,hs+b);b+=h;if(h<hmin)hmin=h;}else{int k=(int)K;for(int i=0;i<k;i++){uint16_t t;int d;do{t=R(n);d=0;for(int q=0;q<i;q++)if(hs[b+q]==t)d=1;}while(d);hs[b+i]=t;}b+=k;hmin=k;}}
  cp[m]=a;hp[m]=b;int th=hmin;
  size_t wd=(n+63)/64;uint64_t*M=calloc(wd*n,8); // M[input] = bitset of memory rows
  uint32_t*ld=calloc(n,4);int*gt=calloc(m,sizeof(int));
  for(int k=0;k<m;k++){int c=cp[k+1]-cp[k];if(!c)continue;uint32_t o=R(n);int lo=0;while(lo<c&&cs[cp[k]+lo]<o)lo++;int got=0;
    for(int t=0;t<c&&(s<=0||got<s);t++){size_t e=cp[k]+(lo+t)%c;if(!sg[e])continue;got++;int i=cs[e];ld[i]++;for(uint32_t q=hp[k];q<hp[k+1];q++)M[hs[q]*wd+(i>>6)]|=1ULL<<(i&63);}gt[k]=got;}
  size_t on=0;for(size_t i=0;i<wd*n;i++)on+=__builtin_popcountll(M[i]);
  double w=s>0?u/(2.0*s):1.0; if(sgn){w=0;for(int j=0;j<m;j++)if(gt[j]){double g=gt[j]>1?gt[j]-1:1,x=(cp[j+1]-cp[j])/(2*g);if(x>w)w=x;}} // +1/-1: strong enough for the weakest column, with one hit on a -1 to spare
  if(w<0.5)w=0.5; if(mode==3)w=1.0;
  FILE*D=fopen(getenv("SIM_DUMP"),"w");fprintf(D,"%.17g\n",w);
  for(int k=0;k<m;k++){for(int e=cp[k];e<cp[k+1];e++)fprintf(D,"%d ",sg[e]?cs[e]+1:-(cs[e]+1));fprintf(D,"\n");for(int q=hp[k];q<hp[k+1];q++)fprintf(D,"%d ",hs[q]);fprintf(D,"\n");}
  for(int i=0;i<n;i++){for(int q=0;q<n;q++)if(M[q*wd+(i>>6)]>>(i&63)&1)fprintf(D,"%d ",q);fprintf(D,"\n");}
  // inverted index
  uint32_t*ip=calloc(n+2,4),*il=malloc(4*a);uint8_t*is=malloc(a);
  for(size_t e=0;e<a;e++)ip[cs[e]+2]++;for(int i=2;i<n+2;i++)ip[i]+=ip[i-1];
  for(int j=0;j<m;j++)for(uint32_t e=cp[j];e<cp[j+1];e++){uint32_t p=ip[cs[e]+1]++;il[p]=j;is[p]=sg[e];}
  uint16_t*cnt=calloc(n,2);float*sc=calloc(m,4);uint32_t*tl=malloc(4*(size_t)m+16);
  int only=ac>10?atoi(av[10]):0;for(int v=1;v<=3;v++){if(only&&v!=only){printf("%d 0 0 0 0 0 ",v);continue;}int bad=0,miss=0,extra=0;double sp=0;int T=(v==1&&m<trials)?m:trials;
    for(int t=0;t<T;t++){int A[3];for(int i=0;i<v;i++){int d;do{A[i]=(v==1&&T==m)?t:R(m);d=0;for(int q=0;q<i;q++)d|=A[q]==A[i];}while(d);}
      memset(cnt,0,2*n);
      for(int i=0;i<v;i++)for(uint32_t q=hp[A[i]];q<hp[A[i]+1];q++){uint64_t*c=M+hs[q]*wd;for(size_t x=0;x<wd;x++){uint64_t z=c[x];while(z){cnt[(x<<6)+__builtin_ctzll(z)]++;z&=z-1;}}}
      uint32_t nt=0;int lit=0;
      for(int i=0;i<n;i++)if(cnt[i]>=th){lit++;float y=w*(mode?1:(cnt[i]-th+1));for(uint32_t p=ip[i];p<ip[i+1];p++){uint32_t j=il[p];if(sc[j]==0)tl[nt++]=j;sc[j]+=is[p]?y:-y;if(sc[j]==0)sc[j]=1e-9f;}}
      sp+=lit;int ms=0,ex=0;
      for(int i=0;i<v;i++){int j=A[i];float N=cp[j+1]-cp[j];if(!(N>0&&2*sc[j]>=N-1e-3f))ms=1;}
      for(uint32_t q=0;q<nt;q++){uint32_t j=tl[q];float N=cp[j+1]-cp[j];if(2*sc[j]>=N-1e-3f){int in=0;for(int i=0;i<v;i++)in|=(uint32_t)A[i]==j;if(!in)ex=1;}}
      fprintf(D,"T");for(int i=0;i<v;i++)fprintf(D," %d",A[i]);fprintf(D," |");for(uint32_t q=0;q<nt;q++){uint32_t j=tl[q];float N=cp[j+1]-cp[j];if(2*sc[j]>=N-1e-3f)fprintf(D," %d",j);}fprintf(D,"\n");
      for(uint32_t q=0;q<nt;q++)sc[tl[q]]=0;
      bad+=ms|ex;miss+=ms;extra+=ex;}
    printf("%d %d %d %d %d %.2f ",v,T,bad,miss,extra,sp/T);}
  fclose(D);printf("%.4f %d %d\n",(double)on/((double)n*n),u,zero);return 0;}
