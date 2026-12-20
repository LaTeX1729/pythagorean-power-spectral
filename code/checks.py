# SPDX-License-Identifier: MIT
# Checks for the two-prime-factor case n = c^2 - 1.
from sympy import factorint, integer_nthroot, isprime, perfect_power
from math import gcd

def spectral_basis(n):
    f = factorint(n)
    out = []
    for p, e in f.items():
        q = p**e; u = n//q
        out.append((q, u*pow(u, -1, q) % n))
    return out

def prime_or_power(m):
    return isprime(m) or bool(perfect_power(m))

# (1) explicit formulas, odd c = 2^(s+1) +- 1
for s in range(2, 70):
    for sign in (+1, -1):
        Q = 2**s + sign; c = 2**(s+1) + sign; n = c*c - 1
        assert n == 2**(s+2)*Q
        e2 = 4**s; eQ = Q*(3*Q - 2*sign)
        assert e2 + eQ == n + 1 and e2 % Q == 1 and eQ % 2**(s+2) == 1 and e2 % 2**(s+2) == 0 and eQ % Q == 0
        assert gcd(Q, 3*Q - 2*sign) == 1
print("explicit odd-c formulas verified for 2 <= s < 70")

# (2) even c: basis = consecutive triangular numbers
for c in range(4, 20000, 2):
    P, R = c-1, c+1; n = P*R
    eP = c*(c+1)//2; eR = c*(c-1)//2      # eP = 1 mod P, 0 mod R
    assert eP % P == 1 and eP % R == 0 and eR % R == 1 and eR % P == 0 and eP + eR == n + 1
print("even-c triangular formulas verified for c < 20000")

# (3) brute force: all c with omega(c^2-1) = 2, test power spectral
hits = []
for c in range(2, 300000):
    n = c*c - 1
    f1 = factorint(c-1); f2 = factorint(c+1)
    primes = set(f1) | set(f2)
    if len(primes) != 2: continue
    B = spectral_basis(n)
    assert sum(e for _, e in B) == n + 1
    if all(prime_or_power(e) for _, e in B):
        hits.append((n, c, B))
print("power spectral n = c^2-1 with two prime factors, c < 300000:", hits)
