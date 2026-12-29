# How many parties does a weak measurement need to show Bell nonlocality?

Paper, programs and Lean proofs for **"Critical visibility for multipartite Bell nonlocality with one sharp and one noisy Pauli measurement"** by Scott Kesselman.

**The claim.** N parties share a state of N qubits. In each run every party chooses one of two measurements: a sharp σz or a noisy σx. The visibility v says how reliable the noisy one is: where a perfect σx measurement would always give +, it gives + with probability (1+v)/2. First let all parties have the same v. Let v\*(N) be the largest v at which every N-qubit state still has a local hidden variable model. Then N·v\*(N) → π/2. So for small v, about π/(2v) parties are needed, and enough, for this pair of measurements to violate some Bell inequality.

**Different visibilities (new in version 2).** Party i has its own v_i. If the angles arctan v_i add up to at least π/2, some state is nonlocal. For every τ < π/2, if the v_i add up to at most τ and each is below a bound that depends only on τ, every state has a local hidden variable model. The bound is not explicit.

The paper is [`paper/bell-threshold.pdf`](paper/bell-threshold.pdf). Archived versions: [doi:10.5281/zenodo.25759107](https://doi.org/10.5281/zenodo.25759107) leads to the latest one; version 1 is [doi:10.5281/zenodo.25759108](https://doi.org/10.5281/zenodo.25759108).

## What has been checked, and what hasn't

| Part | Status |
|---|---|
| Main theorem, N·v\*(N) → π/2 | Proved in Lean 4, by a somewhat different proof from the printed one |
| Different visibilities: both halves, and the statement for sequences | Proved in Lean 4, by a somewhat different proof from the printed one |
| Number of parties; other angles; explicit local model for (1+v)^N ≤ 2; violation above the stated bound; trees | Proved in Lean 4 |
| Exact value for three parties, v\*(3) = 0.50163… | Computer-assisted, with two separately written programs. Not in Lean |
| Exact value for two parties | Follows from earlier work by Hall and Cheng. Not in Lean |
| That v\*(N) equals the upper bound for every N | Conjecture, open for N ≥ 4 |

The section "Formal verification" in the paper gives the full list, including what is not formalised. Lean checks the proofs. It can't check that the definitions say what the field would expect, or that the result is new.

**No human expert has checked this work yet.** If you know the area and see that something is wrong, already known, or oddly set up, please open an issue.

## Use of AI

The statements, proofs, programs, formal proofs and text were produced with AI systems (Claude, Anthropic; Codex, OpenAI) working under the author's direction.

## Contents

| Folder | Content |
|---|---|
| `paper/` | The paper, as PDF and LaTeX source |
| `code/` | The three-party enumeration. Its `README.md` says how to run it |
| `lean/` | The Lean 4 proofs. Its `README.md` says how to check them and which theorem is which |

The paper calls the files in `code/` and `lean/` its ancillary files.

## Licence

Programs and Lean files: Apache License 2.0 (`LICENSE`). The paper in `paper/`: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). `code/sliwa46.txt` transcribes inequalities from C. Śliwa, arXiv:quant-ph/0305190.
