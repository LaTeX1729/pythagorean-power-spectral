# SPDX-License-Identifier: MIT
# Three prime factors: checks for Section 6 of the notes.
#  (1) the finitely many candidates left by the proof of Theorem 6.4, with their spectral bases;
#  (2) the explicit elements t^2, R^2, R(3R-2e) used in the proof, on every three-factor n in range;
#  (3) brute force: all n with three prime factors, index 1 or 2, spectral sum c^2, c < CMAX,
#      whose basis consists of perfect squares.
import sys
from math import isqrt
from sympy import factorint

def basis(n, f=None):
    f = f or factorint(n)
    out = {}
    for p, e in f.items():
        q = p**e; u = n//q
        out[q] = u*pow(u, -1, q) % n
    return out

def is_sq(m):
    r = isqrt(m); return r*r == m

def show(n):
    B = basis(n); s = sum(B.values()); idx = (s - 1)//n
    f = " * ".join("%d^%d" % (p, e) if e > 1 else str(p) for p, e in sorted(factorint(n).items()))
    desc = ", ".join("%d%s [mod %d]" % (v, "=%d^2" % isqrt(v) if is_sq(v) else " (not a square)", q)
                     for q, v in sorted(B.items()))
    print("n = %d = %s: index %d, sum %d%s; basis %s" %
          (n, f, idx, s, " = %d^2" % isqrt(s) if is_sq(s) else "", desc))
    return idx, all(is_sq(v) for v in B.values()), is_sq(s)

print("(1) candidates from the proof")
print(" index 1, type B, n = 4t(t+1), t = 24, 80, 288, 48:")
for t in (24, 80, 288, 48): show(4*t*(t+1))
print(" index 2, type B, n = 2t(t+1), t = 24, 80, 288, 48:")
for t in (24, 80, 288, 48): show(2*t*(t+1))
print(" index 2, type A, s = 9, n = 2 * 2^9 * (2^9+1):")
show(2*2**9*(2**9+1))

CMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 300000
found = []
nA = nB = nC = 0
for c in range(3, CMAX):
    f1 = factorint(c - 1); f2 = factorint(c + 1)
    F = dict(f1)
    for p, e in f2.items(): F[p] = F.get(p, 0) + e
    for idx in (1, 2):
        if idx == 2 and c % 2 == 0: continue
        f = dict(F)
        if idx == 2: f[2] -= 1
        if len(f) != 3: continue
        n = (c*c - 1)//idx
        B = basis(n, f)
        s = sum(B.values())
        if c % 2 == 1:
            m = (c - 1)//2
            t = m if m % 2 == 0 else m + 1
            R = c - t; e = R - t
            assert n == (4//idx)*t*R and c == 2*t + e
            vals = set(B.values())
            # the element attached to R (type B) or the coarse idempotent (type A)
            if len(factorint(R)) == 1:          # type B: R is a prime power
                nB += 1
                if idx == 2 or t % 4 == 0:
                    assert B[R] == t*t
                if idx == 1 and t % 4 == 0:   # the other two sum to E or E + n, E = R(3R-2e)
                    assert s - t*t in (R*(3*R - 2*e), R*(3*R - 2*e) + n)
                if idx == 2:                  # the other two sum to R^2 or R^2 + n
                    assert s - t*t in (R*R, R*R + n)
            else:                               # type A: t is a power of two
                nA += 1
                q2 = 2**f[2]
                if idx == 2: assert B[q2] == R*R
                if idx == 1 and t % 4 == 0: assert B[q2] == R*(3*R - 2*e)
        else:
            nC += 1
            assert c*(c+1)//2 in B.values() or c*(c-1)//2 in B.values()
        if s == idx*n + 1 and all(is_sq(v) for v in B.values()):
            found.append((n, idx, c, sorted(B.values())))
print("(2) explicit elements verified on all three-factor n with c <", CMAX,
      "(type A: %d, type B: %d, type C: %d cases)" % (nA, nB, nC))
print("(3) three-factor n with all-square basis and spectral sum c^2, c <", CMAX, ":")
for x in found: print("   ", x)
