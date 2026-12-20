# SPDX-License-Identifier: MIT
# Classify the output of ./search into the three Pell families and emit a LaTeX table.
import sys
from sympy import factorint
rows = sorted(tuple(map(int, l.split())) for l in open(sys.argv[1]))
def fam(a, b, c):
    f = []
    if abs(a - b) == 1: f.append("I")
    for x, y in ((a, b), (b, a)):
        if c == 2*y + 1 and y % 4 == 0: f.append("II")
        if c == 2*x - 1 and x % 4 == 3: f.append("III")
    return sorted(set(f))
def tex_fact(n):
    return r" \cdot ".join((str(p) if e == 1 else "%d^{%d}" % (p, e)) for p, e in sorted(factorint(n).items()))
out = []
for c, a, b, g in rows:
    assert a*a + b*b == c*c and (a*b)**2 % (c*c - 1) == 0
    f = fam(a, b, c)
    assert f, (a, b, c)
    assert g == 1
    out.append(r"$%d$ & $%d$ & $%d$ & %s & $%s$ \\" % (a, b, c, ", ".join(f), tex_fact(c*c - 1)))
    print(a, b, c, f, factorint(c*c-1))
open("table_idempotent_triples.tex", "w").write("\n".join(out) + "\n")
print(len(rows), "triples, all primitive, all in families I-III")

# Independent generation of the families from Pell recurrences, compared with the search output
N = 10**9
gen = set()
a, c = 3, 5; pa, pc = 0, 1          # family I: consecutive legs; c_{j+1} = 6 c_j - c_{j-1}; (2a+1) likewise
x, px = 7, 1                        # x = 2a+1 for the smaller leg a
while c <= N:
    s = (x - 1)//2; gen.add((c, s, s + 1)); assert s*s + (s+1)**2 == c*c
    x, px = 6*x - px, x; c, pc = 6*c - pc, c
X, Y = 2, 1                         # (2+sqrt3)^j
j = 1
while True:
    if j % 2 == 1 and X > 2:        # family II: X = 3b+2
        b = (X - 2)//3; cc = 2*b + 1
        if cc > N: break
        assert Y*Y + b*b == cc*cc and b % 8 == 0
        gen.add((cc, b, Y))
    if j % 4 == 2:                  # family III: X = 3a-2
        aa = (X + 2)//3; cc = 2*aa - 1
        if cc <= N:
            assert aa*aa + Y*Y == cc*cc and aa % 4 == 3
            gen.add((cc, aa, Y))
    X, Y = 2*X + 3*Y, X + 2*Y; j += 1
found = set((c, min(a, b), max(a, b)) for c, a, b, g in rows)
gen = set((c, min(a, b), max(a, b)) for c, a, b in gen)
print("families generated:", len(gen), " search found:", len(found), " equal:", gen == found)
