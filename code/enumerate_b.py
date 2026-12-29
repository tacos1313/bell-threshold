"""Program B, step 1.  Written independently of program A; also the double description method.

Coordinates: u = (1, p, q), p = [z = +1], q = [x = +1], so the 64 points have entries 0 and 1.
Integer arithmetic only.  Needs numba.
Output: facets_b.npy; one representative per class under the 384 symmetries that keep Z and X
apart (reps_b.npy) and the class sizes (sizes_b.npy).
Optional argument: a seed; then the points are inserted in a different, partly random order.
"""
import itertools
import os
import sys
import time
import numpy as np
from numba import njit, prange

HERE = os.path.dirname(os.path.abspath(__file__))
rng = np.random.default_rng(int(sys.argv[1])) if len(sys.argv) > 1 else None

u = np.array([[1, 0, 0], [1, 1, 0], [1, 0, 1], [1, 1, 1]], dtype=np.int64)
V = np.kron(np.kron(u, u), u)
start = [16 * a + 4 * b + c for a, b, c in itertools.product(range(3), repeat=3)]
inv1 = np.rint(np.linalg.inv(u[:3].astype(float))).astype(np.int64)
Inv = np.kron(np.kron(inv1, inv1), inv1)
assert (V[start] @ Inv == np.eye(27, dtype=np.int64)).all()
R = Inv.T.copy()                                      # rows are rays


@njit
def popcount(x):
    c = 0
    while x:
        x &= x - np.uint64(1)
        c += 1
    return c


@njit(parallel=True)
def adjacent(Zp, Zn, Zall, need):
    """pairs (i, j) whose common zero set lies in the zero set of no third ray"""
    out = [np.zeros((0, 2), np.int64) for _ in range(len(Zp))]
    for i in prange(len(Zp)):
        buf = []
        for j in range(len(Zn)):
            c = Zp[i] & Zn[j]
            if popcount(c) < need:
                continue
            k = 0
            for t in range(len(Zall)):
                if (Zall[t] & c) == c:
                    k += 1
                    if k > 2:
                        break
            if k == 2:
                buf.append((i, j))
        a = np.zeros((len(buf), 2), np.int64)
        for q in range(len(buf)):
            a[q, 0] = buf[q][0]
            a[q, 1] = buf[q][1]
        out[i] = a
    return out


def zero_sets(R, done):
    S = R @ V[done].T
    assert (S >= 0).all()
    Z = np.zeros(len(R), np.uint64)
    for k, i in enumerate(done):
        Z |= np.where(S[:, k] == 0, np.uint64(1) << np.uint64(i), np.uint64(0))
    return Z


t0 = time.time()
done = list(start)
rest = [i for i in range(64) if i not in start]
while rest:
    S = R @ V[rest].T
    cost = (S > 0).sum(0).astype(np.int64) * (S < 0).sum(0)
    pick = int(np.argmin(cost)) if rng is None else int(rng.choice(np.argsort(cost)[:4]))
    h = rest.pop(pick)
    s = R @ V[h]
    Z = zero_sets(R, done)
    P, N, O = np.where(s > 0)[0], np.where(s < 0)[0], np.where(s == 0)[0]
    if len(N):
        pr = np.concatenate(adjacent(Z[P], Z[N], Z, 25))
        p, n = P[pr[:, 0]], N[pr[:, 1]]
        new = s[p][:, None] * R[n] - s[n][:, None] * R[p]
        assert np.abs(new).max() < 2 ** 40
        new //= np.gcd.reduce(new, axis=1)[:, None]
        R = np.concatenate([R[P], R[O], new])
    done.append(h)
    print(len(done), 'points, rays', len(R), 'time %.0f s' % (time.time() - t0), flush=True)
R = np.unique(R, axis=0)
S = R @ V.T
assert (S >= 0).all()
print('facets:', len(R))
np.save(os.path.join(HERE, 'facets_b.npy'), R)


def permutations_of_points(with_exchange):
    """action of the symmetries on the 64 points"""
    ans = [(int(a[1]), int(a[2])) for a in u]
    where = {a: i for i, a in enumerate(ans)}
    one = []
    for sw in ((False, True) if with_exchange else (False,)):
        for f, g in itertools.product((0, 1), repeat=2):
            one.append([where[((q, p) if sw else (p, q))[0] ^ f, ((q, p) if sw else (p, q))[1] ^ g]
                        for p, q in ans])
    G = []
    for o in itertools.product(one, repeat=3):
        for pi in itertools.permutations(range(3)):
            row = []
            for abc in itertools.product(range(4), repeat=3):
                e = [o[k][abc[pi[k]]] for k in range(3)]
                row.append(16 * e[0] + 4 * e[1] + e[2])
            G.append(row)
    return np.array(G)


S = S.astype(np.int16)
key = {S[i].tobytes(): i for i in range(len(S))}
for with_exchange in (True, False):
    G = permutations_of_points(with_exchange)
    label = np.full(len(S), -1)
    reps = []
    for i in range(len(S)):
        if label[i] < 0:
            for g in G:                               # KeyError if the list is not closed
                label[key[S[i][g].tobytes()]] = len(reps)
            reps.append(i)
    print('symmetries', len(G), ' classes', len(reps), flush=True)
np.save(os.path.join(HERE, 'reps_b.npy'), R[reps])
np.save(os.path.join(HERE, 'sizes_b.npy'), np.bincount(label))
