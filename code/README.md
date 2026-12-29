# Three-party enumeration (Theorem "Three parties")

`classes205.txt` is the result: one representative of each of the 205 classes of facets, with the
class size, the number of the corresponding inequality in Table 1 of Śliwa (arXiv:quant-ph/0305190),
the critical visibility, and the 27 integer coefficients.

Python 3 with numpy (2.0 or later), sympy and numba. Run in this order; files are written next to
the programs.

| Command | Does | Time |
|---|---|---|
| `python enumerate_a.py` | Program A: all facets, double description, exact integers | 3 to 5 min |
| `python test_a.py` | classes; exact rational test of every class at v = 0.5017 | seconds |
| `python enumerate_b.py` | Program B: all facets, independent code and coordinates | 10 s |
| `python thresholds_b.py` | critical visibility of every class: exact polynomial, root isolated and ordered by rational intervals | 10 s |
| `python compare.py` | A and B give the same list; exact rank test; comparison with Śliwa's 46 inequalities; writes `classes205.txt` | seconds |

`python enumerate_b.py SEED` repeats program B with the points inserted in another order; this can
take much longer.

The proof needs one enumeration and `test_a.py`; the rest is a check. Expected results: 53856
facets, 205 classes, one class (16 facets) not positive semidefinite at 0.5017, identical lists.
`output.txt` is the output of one complete run. `sliwa46.txt` transcribes the inequalities of
Śliwa's Table 1 from the arXiv source.
