"""Program A, step 1.  All facets of the three-party local polytope.

The cone of Bell functionals f = sum_t c_t t, t in {1,Z,X}^3, that are nonnegative at the 64
deterministic points has as extreme rays exactly the facets of the polytope.  They are found by
the double description method in exact integers (numpy only, about 3 minutes).

Coordinates: outcomes z, x = +1 or -1; monomials ordered as itertools.product((1,Z,X), repeat=3).
Output: facets_a.npy, one primitive integer vector (c_t) per facet.
"""
import os
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
t0 = time.time()

s = np.array([[1, z, x] for z in (1, -1) for x in (1, -1)], np.int64)
V = np.kron(np.kron(s, s), s)            # 64 points, 27 coordinates
m, d = V.shape

# 27 independent points and the simplicial cone they define
basis = []
for i in range(m):
    if np.linalg.matrix_rank(V[basis + [i]].astype(float)) == len(basis) + 1:
        basis.append(i)
    if len(basis) == d:
        break
R = np.round(np.linalg.inv(V[basis].astype(float)) * 8).astype(np.int64).T
assert (R @ V[basis].T == 8 * np.eye(d, dtype=np.int64)).all()      # exact check of the inverse


def primitive(R):
    return R // np.gcd.reduce(R, axis=1)[:, None]


def tight_sets(R, rows):
    """bit i of the result is set when ray and point i are orthogonal"""
    S = R @ V[rows].T
    M = np.zeros(len(R), np.uint64)
    for c, i in enumerate(rows):
        M |= (S[:, c] == 0).astype(np.uint64) << np.uint64(i)
    return M


R = primitive(R)
done = list(basis)
rest = [i for i in range(m) if i not in basis]
while rest:
    # next point: the one with the fewest (positive, negative) pairs
    S = R @ V[rest].T
    c = int(((S > 0).sum(0) * (S < 0).sum(0)).argmin())
    i = rest.pop(c)
    val = S[:, c]
    T = tight_sets(R, done)
    neg = np.where(val < 0)[0]
    new = []
    for n in neg:
        C = T & T[n]
        C[n] = 0
        w = np.where(np.bitwise_count(C) >= d - 2)[0]
        u, ix, ct = np.unique(C[w], return_index=True, return_counts=True)
        # adjacent to n: common tight set maximal under inclusion and shared by no other ray
        inside = (u[:, None] & u[None, :]) == u[:, None]
        q = w[ix[(inside.sum(1) == 1) & (ct == 1)]]
        q = q[val[q] > 0]
        if len(q):
            new.append(primitive(val[q][:, None] * R[n] - val[n] * R[q]))
    R = np.unique(np.vstack([R[val >= 0]] + new), axis=0)
    done.append(i)
    print(len(done), 'points, rays', len(R), 'largest entry', np.abs(R).max(),
          'time %.0f s' % (time.time() - t0), flush=True)

assert len(done) == 64 and (R @ V.T >= 0).all()
print('facets:', len(R))
np.save(os.path.join(HERE, 'facets_a.npy'), R)
