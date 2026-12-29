"""Program A, step 2.  Needs facets_a.npy.

Sorts the facets into classes under the 384 symmetries that keep Z and X apart (permutations of
the parties, sign changes of single outcomes), and tests in exact fractions whether the Bell
operator of each class is positive semidefinite at v = 5017/10000, just above v_*(3) = 0.50163...
"""
import itertools
import os
from fractions import Fraction
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
F = np.load(os.path.join(HERE, 'facets_a.npy'))
T = list(itertools.product(range(3), repeat=3))          # 0 = identity, 1 = Z, 2 = X
pos = {t: i for i, t in enumerate(T)}

symmetries = []
for p in itertools.permutations(range(3)):
    perm = [pos[tuple(t[p[i]] for i in range(3))] for t in T]
    for fl in itertools.product((1, -1), repeat=6):
        sign = [int(np.prod([(1, fl[2 * i], fl[2 * i + 1])[t[i]] for i in range(3)])) for t in T]
        symmetries.append((perm, np.array(sign)))

key = {f.tobytes(): i for i, f in enumerate(F)}
label = -np.ones(len(F), int)
reps = []
for i in range(len(F)):
    if label[i] < 0:
        for perm, sign in symmetries:                    # KeyError if the list is not closed
            label[key[np.ascontiguousarray(F[i][perm] * sign).tobytes()]] = len(reps)
        reps.append(i)
print('facets', len(F), ' classes', len(reps))

# classes when Z and X may also be exchanged at single parties
parent = list(range(len(reps)))


def find(a):
    while parent[a] != a:
        a = parent[a]
    return a


for k in range(8):
    sw = [pos[tuple((0, 2, 1)[a] if (k >> i) & 1 else a for i, a in enumerate(t))] for t in T]
    for r, i in enumerate(reps):
        parent[find(r)] = find(label[key[np.ascontiguousarray(F[i][sw]).tobytes()]])
print('classes with exchange of Z and X:', len({find(r) for r in range(len(reps))}))

P = [np.eye(2, dtype=int), np.diag([1, -1]), np.array([[0, 1], [1, 0]])]
OP = [np.kron(np.kron(P[a], P[b]), P[c]) for a, b, c in T]


def psd(f, v):
    """exact symmetric elimination; v a Fraction"""
    M = [[sum((int(f[k]) * int(OP[k][i, j]) * v ** T[k].count(2) for k in range(27) if OP[k][i, j]),
              Fraction(0)) for j in range(8)] for i in range(8)]
    for k in range(8):
        if M[k][k] < 0:
            return False
        if M[k][k] == 0:
            if any(M[k][j] != 0 for j in range(k, 8)):
                return False
            continue
        for i in range(k + 1, 8):
            q = M[i][k] / M[k][k]
            for j in range(k, 8):
                M[i][j] -= q * M[k][j]
    return True


v = Fraction(5017, 10000)
bad = [r for r, i in enumerate(reps) if not psd(F[i], v)]
print('classes not positive semidefinite at 0.5017:', len(bad),
      ' sizes', [int((label == r).sum()) for r in bad])

# the functional of the paper, 1 + zzz - 2 prod (z+x)/2, times 4
c = np.zeros(27, F.dtype)
c[pos[0, 0, 0]] = c[pos[1, 1, 1]] = 4
for t in itertools.product((1, 2), repeat=3):
    c[pos[t]] -= 1
print('that class is the one of the paper:', [label[key[c.tobytes()]]] == bad)
