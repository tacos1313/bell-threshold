"""Compares the two programs and the published list.  Needs facets_a.npy, facets_b.npy, reps_b.npy,
sizes_b.npy, thresholds_b.txt and sliwa46.txt.  Output: classes205.txt.

sliwa46.txt holds the 46 inequalities of Table 1 of C. Sliwa, arXiv:quant-ph/0305190, one per line:
number, then the 27 coefficients in the order product((1, A1, A2), (1, B1, B2), (1, C1, C2)).
"""
import itertools
import os
from fractions import Fraction
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
load = lambda name: np.load(os.path.join(HERE, name))
A, B, reps, sizes = load('facets_a.npy'), load('facets_b.npy'), load('reps_b.npy'), load('sizes_b.npy')

# (1, [z=1], [x=1]) = (1, (1+z)/2, (1+x)/2): change of coordinates from program B to program A
C = np.array([[2, 0, 0], [1, 1, 0], [1, 0, 1]], np.int64)


def to_a(W):
    c = np.einsum('nijk,ia,jb,kc->nabc', W.reshape(-1, 3, 3, 3), C, C, C).reshape(-1, 27)
    return c // np.gcd.reduce(c, axis=1)[:, None]


setA = {tuple(map(int, r)) for r in A}
setB = {tuple(map(int, r)) for r in to_a(B)}
print('facets A', len(setA), ' facets B', len(setB), ' identical lists:', setA == setB)

# every class consists of facets: the tight points span a space of dimension 26 (exact)
s = np.array([[1, z, x] for z in (1, -1) for x in (1, -1)], np.int64)
V = np.kron(np.kron(s, s), s)


def rank(M):
    M = [[Fraction(int(x)) for x in r] for r in M]
    rk = 0
    for c in range(27):
        p = next((i for i in range(rk, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        for i in range(rk + 1, len(M)):
            if M[i][c]:
                q = M[i][c] / M[rk][c]
                M[i] = [x - q * y for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk


R = to_a(reps)
print('rank of the tight points, all classes:', {rank(V[V @ r == 0]) for r in R})

# orbits of the 46 published inequalities under the full symmetry group (order 3072)
T = list(itertools.product(range(3), repeat=3))
pos = {t: i for i, t in enumerate(T)}
G = []
for p in itertools.permutations(range(3)):
    for sw in itertools.product((False, True), repeat=3):
        perm = [pos[tuple((0, 2, 1)[t[p[i]]] if sw[i] else t[p[i]] for i in range(3))] for t in T]
        for fl in itertools.product((1, -1), repeat=6):
            G.append((perm, np.array([int(np.prod([(1, fl[2 * i], fl[2 * i + 1])[t[i]]
                                                   for i in range(3)])) for t in T])))
number = {}
clash = 0
for line in open(os.path.join(HERE, 'sliwa46.txt')):
    n, *c = map(int, line.split())
    c = np.array(c)
    orbit = {tuple(map(int, c[perm] * sign)) for perm, sign in G}
    clash += any(o in number for o in orbit)
    number.update((o, n) for o in orbit)
print('published inequalities: orbits that meet', clash, ' members', len(number),
      ' identical with our list:', set(number) == setA)

names = [''.join('1ZX'[a] for a in t) for t in T]
th = [line.split(maxsplit=3) for line in open(os.path.join(HERE, 'thresholds_b.txt'))]
assert sum(int(t[1]) for t in th) == len(setA) and len(th) == len(R) == 205
with open(os.path.join(HERE, 'classes205.txt'), 'w', newline='\n') as out:
    out.write('# Facets of the three-party, two-setting, two-outcome local polytope: one representative\n'
              '# per class under permutations of the parties and sign changes of outcomes (Z, X kept apart).\n'
              '# Inequality: sum of coefficient * <monomial> >= 0.\n'
              '# Columns: class; number of facets; number in Sliwa, Table 1; critical v (1 = none below 1);\n'
              '# coefficients of ' + ' '.join(names) + '\n')
    for i, (r, size, v0, _) in enumerate(th, 1):
        c = R[int(r)]
        assert int(size) == sizes[int(r)]
        out.write('%3d %4s %2d %s  %s\n' % (i, size, number[tuple(map(int, c))], v0, ' '.join(map(str, c))))
print('written: classes205.txt; first line of data belongs to published number',
      number[tuple(map(int, R[int(th[0][0])]))])
