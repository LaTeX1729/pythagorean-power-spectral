# SPDX-License-Identifier: MIT
# Power spectral numbers whose spectral sum k*n + 1 is a perfect power c^z with z >= 3.
# For each prime z >= 3 and each c with c^z <= LIMIT, and each index k <= KMAX dividing c^z - 1,
# test n = (c^z - 1)/k.
import sys
from sympy import factorint, isprime, perfect_power, primerange
LIMIT = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**15
KMAX = 6

def prime_or_power(m):
    return m > 1 and (isprime(m) or bool(perfect_power(m)))

def cyclo_factor(c, z):
    # c^z - 1 = (c - 1) * (c^(z-1) + ... + 1), factor the two pieces separately
    f = dict(factorint(c - 1))
    for p, e in factorint((c**z - 1)//(c - 1)).items():
        f[p] = f.get(p, 0) + e
    return f

count = 0
for z in primerange(3, 60):
    c = 2
    while c**z <= LIMIT:
        N = c**z
        f = cyclo_factor(c, z)
        for k in range(1, KMAX + 1):
            if (N - 1) % k: continue
            n = (N - 1)//k
            g = dict(f)
            kk = k
            for p in list(g):
                while kk % p == 0:
                    kk //= p; g[p] -= 1
                if g[p] == 0: del g[p]
            if len(g) < 2 or len(g) - 1 < k: continue
            basis = []
            for p, e in g.items():
                q = p**e; u = n//q
                basis.append(u*pow(u, -1, q))
            count += 1
            if sum(basis) == k*n + 1 and all(prime_or_power(b) for b in basis):
                print("HIT n =", n, "= (%d^%d - 1)/%d" % (c, z, k), "basis", sorted(basis), flush=True)
        c += 1
    print("exponent", z, "done: c <", c, flush=True)
print("candidates tested:", count)
