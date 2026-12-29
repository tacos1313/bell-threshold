import Mathlib

/-!
# Definitions only

`N` places, each a two-level system. At each place one of two questions is asked, `Z` or `X`.
An answer is a `Bool`: `false` is the answer `+1`, `true` is the answer `-1`.
Nothing here is assumed about stories existing; that is what `SMain` proves.
-/

open Finset Matrix
open scoped ComplexOrder

namespace OneStory

/-- One answer at each of the `N` places. Also labels the `Z` basis states. -/
abbrev Ans (N : ℕ) := Fin N → Bool

/-- `false` means the answer `+1`, `true` means `-1`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- The Pauli matrix `Z`. -/
noncomputable def pauliZ : Matrix Bool Bool ℂ := Matrix.diagonal fun b => (sgn b : ℂ)

/-- The Pauli matrix `X`. -/
def pauliX : Matrix Bool Bool ℂ := Matrix.of fun b c => if b = c then 0 else 1

/-- The effect for the answer `b` to the sharp question `Z`: `(1 ± Z)/2`. -/
noncomputable def askZ (b : Bool) : Matrix Bool Bool ℂ := (1 / 2 : ℂ) • (1 + (sgn b : ℂ) • pauliZ)

/-- The effect for the answer `b` to the question `X` when its average is multiplied by `v`:
`(1 ± v X)/2`. At `v = 1` this is the sharp `X`. -/
noncomputable def askX (v : ℝ) (b : Bool) : Matrix Bool Bool ℂ :=
  (1 / 2 : ℂ) • (1 + ((v * sgn b : ℝ) : ℂ) • pauliX)

/-- The tensor product effect: places in `S` are asked `X`, the rest are asked `Z`, and the
answers are `a`. -/
noncomputable def effect {N : ℕ} (v : ℝ) (S : Finset (Fin N)) (a : Ans N) :
    Matrix (Ans N) (Ans N) ℂ :=
  Matrix.of fun y y' => ∏ i, (if i ∈ S then askX v (a i) else askZ (a i)) (y i) (y' i)

/-- The quantum table (Born rule): the chance of the answers `a` when the places in `S` are asked
`X` and the rest are asked `Z`. Kept complex; that it is real is part of what is proved. -/
noncomputable def table {N : ℕ} (ρ : Matrix (Ans N) (Ans N) ℂ) (v : ℝ) (S : Finset (Fin N))
    (a : Ans N) : ℂ := (ρ * effect v S a).trace

/-- Any joint state of the `N` places. -/
structure IsState {N : ℕ} (ρ : Matrix (Ans N) (Ans N) ℂ) : Prop where
  psd : ρ.PosSemidef
  trace_one : ρ.trace = 1

/-- What is seen when all `2N` answers are fixed (`z` to `Z`, `x` to `X`) and the places in `S`
are asked `X`. -/
def seen {N : ℕ} (S : Finset (Fin N)) (z x : Ans N) : Ans N := fun i => if i ∈ S then x i else z i

/-- `P` is one story: a joint probability for all `2N` answers that gives back every table in which
each place is asked one of its two questions. -/
structure IsStory {N : ℕ} (ρ : Matrix (Ans N) (Ans N) ℂ) (v : ℝ) (P : Ans N → Ans N → ℝ) :
    Prop where
  nonneg : ∀ z x, 0 ≤ P z x
  total : ∑ z, ∑ x, P z x = 1
  tables : ∀ (S : Finset (Fin N)) (a : Ans N),
    ((∑ z, ∑ x, if seen S z x = a then P z x else 0 : ℝ) : ℂ) = table ρ v S a

/-! ### The construction in claim A -/

/-- The chance of the `Z` answers `z`. -/
def pz {N : ℕ} (ρ : Matrix (Ans N) (Ans N) ℂ) (z : Ans N) : ℝ := (ρ z z).re

/-- `z` with the answers in `S` flipped. -/
def flip {N : ℕ} (z : Ans N) (S : Finset (Fin N)) : Ans N := fun i => if i ∈ S then !(z i) else z i

/-- The mean, given `z`, of the product of the `X` answers in `S`. -/
noncomputable def mean {N : ℕ} (ρ : Matrix (Ans N) (Ans N) ℂ) (v : ℝ) (S : Finset (Fin N))
    (z : Ans N) : ℝ :=
  if pz ρ z + pz ρ (flip z S) = 0 then 0
  else v ^ S.card * (2 * (ρ z (flip z S)).re) / (pz ρ z + pz ρ (flip z S))

/-- The joint weight: draw `z` with chance `p(z)`, then `x` with chance
`2^(-N) (1 + Σ_{S ≠ ∅} m_S(z) Π_{i ∈ S} x_i)`. -/
noncomputable def story {N : ℕ} (ρ : Matrix (Ans N) (Ans N) ℂ) (v : ℝ) (z x : Ans N) : ℝ :=
  pz ρ z * ((1 / 2) ^ N *
    (1 + ∑ S ∈ univ.erase (∅ : Finset (Fin N)), mean ρ v S z * ∏ i ∈ S, sgn (x i)))

/-! ### Two ways to read the factor `v` -/

/-- The state after each place's private note of its `Z` answer: every entry is multiplied by `v`
for each place where row and column differ. -/
noncomputable def noted {N : ℕ} (v : ℝ) (ρ : Matrix (Ans N) (Ans N) ℂ) :
    Matrix (Ans N) (Ans N) ℂ :=
  Matrix.of fun y y' => ρ y y' * ∏ i, if y i = y' i then 1 else (v : ℂ)

/-- With the places in `S` asked `X`: the average of the product of the `X` answers in `T`, counted
only when the `Z` answers outside `S` are those of `b`. -/
noncomputable def average {N : ℕ} (ρ : Matrix (Ans N) (Ans N) ℂ) (v : ℝ) (S T : Finset (Fin N))
    (b : Ans N) : ℂ :=
  ∑ a, if (∀ i, i ∉ S → a i = b i) then (∏ i ∈ T, (sgn (a i) : ℂ)) * table ρ v S a else 0

end OneStory
