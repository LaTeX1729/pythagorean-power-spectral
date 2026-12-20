// SPDX-License-Identifier: MIT
// Power spectral numbers whose spectral sum is a perfect square.
// For each c <= CMAX and each index k <= KMAX with k | c^2 - 1, put n = (c^2-1)/k,
// compute the spectral basis of Z_n, and report n when
//   (i) the basis sums to k*n + 1 = c^2, and
//   (ii) every basis element is a prime or a perfect power.
// Usage: ./square_sums CMAX KMAX
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static uint32_t *spf;
static u64 mulmod(u64 a,u64 b,u64 m){ return (u128)a*b%m; }
static u64 powmod(u64 a,u64 e,u64 m){ u64 r=1; a%=m; while(e){ if(e&1) r=mulmod(r,a,m); a=mulmod(a,a,m); e>>=1;} return r; }
static int isprime(u64 n){
    if(n<2) return 0;
    static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
    for(int i=0;i<12;i++){ if(n%sp[i]==0) return n==sp[i]; }
    u64 d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
    for(int i=0;i<12;i++){ u64 x=powmod(sp[i],d,n); if(x==1||x==n-1) continue; int comp=1;
        for(int r=1;r<s;r++){ x=mulmod(x,x,n); if(x==n-1){comp=0;break;} } if(comp) return 0; }
    return 1;
}
static u64 ipow(u64 b,int e){ u128 r=1; for(int i=0;i<e;i++){ r*=b; if(r>(u128)1<<63) return 0; } return (u64)r; }
// returns exponent e>=2 and sets *base if m = base^e (largest e), else 0
static int perfect_power(u64 m,u64 *base){
    if(m<4) return 0;
    for(int e=62;e>=2;e--){
        u64 r=(u64)llroundl(powl((long double)m,1.0L/e));
        for(u64 t=(r>1?r-1:1); t<=r+1; t++){ if(t>=2 && ipow(t,e)==m){ *base=t; return e; } }
    }
    return 0;
}
static u64 inv(u64 a,u64 m){ // inverse of a mod m, gcd=1
    __int128 t=0,nt=1,r=m,nr=a%m; while(nr){ __int128 q=r/nr,x=t-q*nt; t=nt; nt=x; x=r-q*nr; r=nr; nr=x; } if(t<0) t+=m; return (u64)t; }
int main(int argc,char**argv){
    u64 CMAX=argc>1?strtoull(argv[1],0,10):1000000; int KMAX=argc>2?atoi(argv[2]):6;
    spf=calloc(CMAX+2,sizeof(uint32_t));
    for(u64 i=2;i<=CMAX+1;i++) if(!spf[i]) for(u64 j=i;j<=CMAX+1;j+=i) if(!spf[j]) spf[j]=i;
    for(u64 c=3;c<=CMAX;c++){
        // factor c^2-1 = (c-1)(c+1)
        u64 P[40]; int E[40]; int np=0;
        u64 parts[2]={c-1,c+1};
        for(int h=0;h<2;h++){ u64 x=parts[h]; while(x>1){ u64 p=spf[x]; int e=0; while(x%p==0){x/=p;e++;}
            int f=-1; for(int i=0;i<np;i++) if(P[i]==p) f=i; if(f<0){P[np]=p;E[np]=e;np++;} else E[f]+=e; } }
        for(int k=1;k<=KMAX;k++){
            u128 N=(u128)c*c-1; if(N%k) continue; u64 n=(u64)(N/k);
            // prime powers of n
            u64 Q[40]; int nq=0; int kk=k; 
            for(int i=0;i<np;i++){ int e=E[i]; int kc=kk; while(kc%P[i]==0){kc/=P[i]; e--;} if(e>0){ u64 q=1; for(int j=0;j<e;j++) q*=P[i]; Q[nq++]=q; } }
            if(nq<2 || nq-1<k) continue;                 // index is at most (#factors - 1)
            u128 sum=0; int ok=1; u64 B[40];
            for(int i=0;i<nq&&ok;i++){ u64 u=n/Q[i]; u64 e=(u64)((u128)u*inv(u%Q[i],Q[i])); B[i]=e; sum+=e;
                u64 b; if(!(isprime(e)||perfect_power(e,&b))) ok=0; }
            if(!ok || sum!=(u128)k*n+1) continue;
            printf("n=%llu c=%llu index=%d basis:",n,c,k);
            for(int i=0;i<nq;i++){ u64 b; int e=perfect_power(B[i],&b); if(e) printf(" %llu=%llu^%d [mod %llu]",B[i],b,e,Q[i]); else printf(" %llu=prime [mod %llu]",B[i],Q[i]); }
            printf("\n"); fflush(stdout);
        }
    }
    return 0;
}
