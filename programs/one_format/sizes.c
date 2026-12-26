// Smallest one-layer reshuffling steps in the format of Theorem L, certified exact for every set of at most v active features.
// Every feature j has one key in each of C blocks of P keys (balanced random keys). For every number p of the new state the weights w must satisfy
//   |sum of w over the keys of j  -  [j is sent to a feature with key p]| < 1/(2v)    for every feature j                 (v >= 2)
//   the same sum is above 1/2 for the features that are sent there and below 1/2 for all others                           (v = 1)
// Then 2v ReLU units give the number exactly. The weights are rounded to whole numbers over 4096 and the conditions are checked in whole numbers.
// This is gradient descent (Adam) on the tolerance loss, with every feature shown in every step. RANDOM_START=1: from random weights.
// usage: ./sizes m C P v seed iterations            build: gcc -O3 -march=native -ffast-math -fopenmp sizes.c -o sizes -lm
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
static uint64_t s_; static uint64_t rnd(){ uint64_t z=(s_+=0x9e3779b97f4a7c15ull); z=(z^(z>>30))*0xbf58476d1ce4e5b9ull; z=(z^(z>>27))*0x94d049bb133111ebull; return z^(z>>31);} 
static void shuffle(int*a,int m){ for(int i=0;i<m;i++)a[i]=i; for(int i=m-1;i>0;i--){int j=rnd()%(i+1),t=a[i];a[i]=a[j];a[j]=t;} }
int main(int n_,char**a){
  int m=atoi(a[1]),C=atoi(a[2]),P=atoi(a[3]),v=atoi(a[4]); s_=atoi(a[5]); int IT=atoi(a[6]), d=C*P;
  int*pi=malloc(4*m),*q=malloc(4*m); int*K=malloc(4ul*C*m);
  int tries=0,dup; do{ for(int c=0;c<C;c++){shuffle(q,m);for(int j=0;j<m;j++)K[j*C+c]=c*P+q[j]%P;}     // redraw until no two features share all keys
    dup=0; int H=1<<22; int*h=malloc(4l*H); memset(h,-1,4l*H);
    for(int j=0;j<m&&!dup;j++){ uint64_t z=1469598103934665603ull; for(int c=0;c<C;c++)z=(z^K[j*C+c])*1099511628211ull; z^=z>>29; int i=z%H;
      while(h[i]>=0){ if(!memcmp(K+h[i]*C,K+j*C,4*C)){dup=1;break;} i=(i+1)%H;} if(!dup)h[i]=j; } free(h);} while(dup&&++tries<50);
  if(dup){printf("m=%d C=%d P=%d: two features share all keys\n",m,C,P);return 1;}
  shuffle(pi,m); float lim=v==1?0.42f:0.84f/(2*v); int fail=0; double worst=0,wmax=0; long nbad=0;
  #pragma omp parallel for schedule(dynamic,4) reduction(+:fail,nbad) reduction(max:worst,wmax)
  for(int p=0;p<d;p++){ if(fail>8) continue;
    float*w=calloc(d,4),*M=calloc(d,4),*S=calloc(d,4),*G=malloc(4*d); char*T=calloc(m,1); int s=0;
    for(int j=0;j<m;j++) if(K[pi[j]*C+p/P]==p){T[j]=1;s++; for(int c=0;c<C;c++)w[K[j*C+c]]+=1.f/C;}
    for(int i=0;i<d;i++) w[i]-=(float)s/m;                                                               // start: average of the members minus the mean
    if(getenv("RANDOM_START")){ uint64_t z=1234567+p; for(int i=0;i<d;i++){ z=z*6364136223846793005ull+1442695040888963407ull; w[i]=((z>>33)/2147483648.0-1)*.6f/sqrtf(C); } }  // random start
    float lr=.01f; int bad=1;
    for(int t=1;t<=IT&&bad;t++){ memset(G,0,4*d); bad=0;
      for(int j=0;j<m;j++){ const int*k=K+j*C; float y=0; for(int c=0;c<C;c++)y+=w[k[c]]; float e=y-T[j],r;
        if(v==1) r=T[j]?(e<-lim?e+lim:0):(e>lim?e-lim:0); else r=e>lim?e-lim:e<-lim?e+lim:0;
        if(r!=0){bad++; for(int c=0;c<C;c++)G[k[c]]+=r;} }
      if(!bad)break; float b1=1-powf(.9f,t),b2=1-powf(.99f,t),l=lr*(1-.9f*t/IT)/b1;
      for(int i=0;i<d;i++){M[i]=.9f*M[i]+.1f*G[i];S[i]=.99f*S[i]+.01f*G[i]*G[i]; w[i]-=l*M[i]/(sqrtf(S[i]/b2)+1e-8f);} }
    long Q=4096; long*W=malloc(8l*d); for(int i=0;i<d;i++){W[i]=lrintf(w[i]*Q); if(fabs((double)W[i]/Q)>wmax)wmax=fabs((double)W[i]/Q);}
    long nb=0; for(int j=0;j<m;j++){ long y=0; for(int c=0;c<C;c++)y+=W[K[j*C+c]];
      double e=fabs((double)y/Q-T[j]); if(v>1&&e>worst)worst=e; int ok= v==1 ? (T[j]? 2*y>Q : 2*y<Q) : 2*v*labs(y-Q*T[j])<Q; nb+=!ok; }
    if(nb)fail++; nbad+=nb; free(w);free(M);free(S);free(G);free(T);free(W); }
  if(fail) printf("m=%d C=%d P=%d v=%d: numbers=%d units=%d units/m=%.3f  NO weights found (stopped after %d of %d numbers failed)\n",m,C,P,v,d,2*v*d,2.*v*d/m,fail,d);
  else printf("m=%d C=%d P=%d v=%d: numbers=%d units=%d units/m=%.3f  EXACT for every set, checked in whole numbers; largest error %.4f, largest weight %.3f\n",m,C,P,v,d,2*v*d,2.*v*d/m,worst,wmax);
  return 0; }
