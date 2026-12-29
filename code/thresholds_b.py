"""Program B, step 2.  Needs reps_b.npy and sizes_b.npy.

For each class the exact critical visibility: the largest v0 such that the Bell operator M(v) is
positive semidefinite on [0, v0].  M(v) >= 0 if and only if the elementary symmetric functions
e_1, ..., e_8 of its eigenvalues are >= 0.  These are integer polynomials in v; their sign changes
in (0, 1) are isolated by rational intervals, compared and ordered in exact arithmetic (sympy).
Only the printed decimals are rounded.
Output: thresholds_b.txt (class, size, threshold, polynomial with that root).
"""
import itertools
import os
from functools import cmp_to_key
import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
W = np.load(os.path.join(HERE, 'reps_b.npy'))
size = np.load(os.path.join(HERE, 'sizes_b.npy'))
v = sp.symbols('v')

# twice the effects 1, (1+Z)/2, (1+vX)/2, as polynomials in v: E[k][degree] is a 2x2 matrix
E = [np.array(a, dtype=object) for a in (
    [[[2, 0], [0, 2]], [[0, 0], [0, 0]]],
    [[[2, 0], [0, 0]], [[0, 0], [0, 0]]],
    [[[1, 0], [0, 1]], [[0, 1], [1, 0]]])]


def kron3(a, b, c):
    out = np.zeros((4, 8, 8), dtype=object)
    for i, j, k in itertools.product(range(2), repeat=3):
        out[i + j + k] += np.kron(np.kron(a[i], b[j]), c[k])
    return out


OPS = [kron3(a, b, c) for a in E for b in E for c in E]


def mul(A, B):
    out = np.zeros((len(A) + len(B) - 1, 8, 8), dtype=object)
    for i in range(len(A)):
        for j in range(len(B)):
            out[i + j] += A[i].dot(B[j])
    return out


def elementary(M):
    """Faddeev-LeVerrier: k e_k = tr(M N_{k-1}), N_k = e_k - M N_{k-1}"""
    N = np.zeros((1, 8, 8), dtype=object)
    for i in range(8):
        N[0][i, i] = 1
    es = []
    for k in range(1, 9):
        A = mul(M, N)
        e = []
        for a in A:
            t = sum(int(a[i, i]) for i in range(8))
            assert t % k == 0
            e.append(t // k)
        es.append(e)
        N = -A
        for deg in range(len(A)):
            for i in range(8):
                N[deg][i, i] += e[deg]
    assert not any(N.ravel())                          # Cayley-Hamilton
    return es


EPS = sp.Rational(1, 10 ** 20)


def roots01(f):
    """rational isolating intervals, width at most EPS, of the roots of f in (0, 1), increasing"""
    out = []
    for (a, b), _ in f.intervals(inf=0, sup=1):
        if a != b:
            a, b = f.refine_root(a, b, eps=EPS)
        out.append((a, b))
    return out


def compare(x, y):
    """-1, 0, 1: exact comparison of two roots given as (interval, irreducible polynomial)"""
    (a, b), f = x
    (c, d), g = y
    if b < c:
        return -1
    if d < a:
        return 1
    # overlapping intervals: accepted only if it is the same root of the same polynomial
    assert f == g and f.count_roots(min(a, c), max(b, d)) == 1
    return 0


never, found = [], []
for r, w in enumerate(W):
    M = sum(int(w[t]) * OPS[t] for t in range(27))
    first = None
    for e in elementary(M):
        if not any(e):
            continue
        assert next(x for x in e if x) > 0             # positive just to the right of 0
        for f, mult in sp.Poly(list(reversed(e)), v).factor_list()[1]:
            # sign changes of e_k in (0, 1): roots of factors of odd multiplicity.  A change only
            # at v = 1 is no violation, so the factors v and v - 1 are left out.
            if mult % 2 and f.eval(0) != 0 and f.eval(1) != 0:
                for iv in roots01(f)[:1]:
                    if first is None or compare((iv, f), first) < 0:
                        first = (iv, f)
    if first is None:
        never.append(r)
    else:
        found.append((r, first))

found.sort(key=cmp_to_key(lambda p, q: compare(p[1], q[1]) or p[0] - q[0]))
with open(os.path.join(HERE, 'thresholds_b.txt'), 'w', newline='\n') as out:
    for r, ((a, b), f) in found:
        out.write('%d %d %.12f %s\n' % (r, size[r], float(a), f.as_expr()))
    for r in never:
        out.write('%d %d %.12f -\n' % (r, size[r], 1))
print('classes', len(W), ' facets covered', int(size.sum()),
      ' never violated for v <= 1:', len(never))
print('three smallest thresholds:')
for r, ((a, b), f) in found[:3]:
    print('  class of size', size[r], ' v = %.12f' % float(a), ' root of', f.as_expr())
assert compare(found[0][1], found[1][1]) < 0
