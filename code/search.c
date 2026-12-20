// SPDX-License-Identifier: MIT
// Search for Pythagorean triples (a,b,c), primitive or not, such that
// a^2 and b^2 are complementary idempotents modulo n = c^2 - 1,
// i.e. (c^2 - 1) | (a*b)^2.   Usage: ./search N   (all c <= N, N <= 2e9)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned long long u64;
typedef unsigned __int128 u128;
static u64 gcd(u64 a, u64 b){ while(b){ u64 t=a%b; a=b; b=t; } return a; }
int main(int argc, char **argv){
    u64 N = argc>1 ? strtoull(argv[1],0,10) : 1000000ULL;
    u64 umax = (u64)sqrtl((long double)N) + 1;
    #pragma omp parallel for schedule(dynamic,16)
    for(u64 u=2; u<=umax; u++){
        for(u64 v=1+(u&1); v<u; v+=2){          // opposite parity
            u64 c0 = u*u+v*v;
            if(c0>N) break;
            if(gcd(u,v)!=1) continue;
            u64 a0 = u*u-v*v, b0 = 2*u*v;
            u128 ab0 = (u128)a0*b0;
            for(u64 g=1; g*c0<=N; g++){
                u64 c = g*c0;
                u128 n = (u128)c*c-1;
                u128 r = ((u128)g*g % n) * (ab0 % n) % n;   // g^2 a0 b0 mod n (g^2<n, so product < n^2 < 2^128)
                if((r*r) % n == 0){
                    #pragma omp critical
                    { printf("%llu %llu %llu %llu\n", c, g*a0, g*b0, g); fflush(stdout); }
                }
            }
        }
    }
    return 0;
}
