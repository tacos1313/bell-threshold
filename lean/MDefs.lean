import SReading
import LMain

/-! # Definitions for the smaller results: critical visibility, tilted pairs, reduced states -/

open Finset Matrix
open scoped ComplexOrder

namespace OneStory

/-- Every state of `N` places has a story (an LHV model) at `v`. -/
def AllLocal (N : ℕ) (v : ℝ) : Prop :=
  ∀ ρ : Matrix (Ans N) (Ans N) ℂ, IsState ρ → ∃ P, IsStory ρ v P

/-- The critical visibility `v_*(N)` is `vstar` of `onestory-large/LMain.lean`, the supremum of this
set. That it is attained is `vstar_isGreatest`. -/
lemma vstar_def (N : ℕ) : vstar N = sSup {v | 0 ≤ v ∧ v ≤ 1 ∧ AllLocal N v} := rfl

/-- `N_c(v)`: the least number of places at which some state has no story at `v`
(`0` if there is none; see `nonlocal_from_Nc`). -/
noncomputable def Nc (v : ℝ) : ℕ := sInf {N | ¬ AllLocal N v}

/-! ### Any second observable -/

/-- The effect `(1 ± B)/2` for the answer `b`. -/
noncomputable def askG (B : Matrix Bool Bool ℂ) (b : Bool) : Matrix Bool Bool ℂ :=
  (1 / 2 : ℂ) • (1 + (sgn b : ℂ) • B)

/-- As `effect`, with the second observable `B` in place of `v X`. -/
noncomputable def effectG {N : ℕ} (B : Matrix Bool Bool ℂ) (S : Finset (Fin N)) (a : Ans N) :
    Matrix (Ans N) (Ans N) ℂ :=
  Matrix.of fun y y' => ∏ i, (if i ∈ S then askG B (a i) else askZ (a i)) (y i) (y' i)

/-- As `table`, with the second observable `B`. -/
noncomputable def tableG {N : ℕ} (B : Matrix Bool Bool ℂ) (ρ : Matrix (Ans N) (Ans N) ℂ)
    (S : Finset (Fin N)) (a : Ans N) : ℂ := (ρ * effectG B S a).trace

/-- As `IsStory`, with the second observable `B`. -/
structure IsStoryG {N : ℕ} (B : Matrix Bool Bool ℂ) (ρ : Matrix (Ans N) (Ans N) ℂ)
    (P : Ans N → Ans N → ℝ) : Prop where
  nonneg : ∀ z x, 0 ≤ P z x
  total : ∑ z, ∑ x, P z x = 1
  tables : ∀ (S : Finset (Fin N)) (a : Ans N),
    ((∑ z, ∑ x, if seen S z x = a then P z x else 0 : ℝ) : ℂ) = tableG B ρ S a

/-- Every state of `N` places has a story for the sharp `Z` and the second observable `B`. -/
def AllLocalG (N : ℕ) (B : Matrix Bool Bool ℂ) : Prop :=
  ∀ ρ : Matrix (Ans N) (Ans N) ℂ, IsState ρ → ∃ P, IsStoryG B ρ P

lemma askG_X (v : ℝ) (b : Bool) : askG ((v : ℂ) • pauliX) b = askX v b := by
  unfold askG askX
  rw [smul_smul, Complex.ofReal_mul, mul_comm]

lemma isStory_iff {N : ℕ} (ρ : Matrix (Ans N) (Ans N) ℂ) (v : ℝ) (P : Ans N → Ans N → ℝ) :
    IsStory ρ v P ↔ IsStoryG ((v : ℂ) • pauliX) ρ P := by
  have e : ∀ S a, tableG ((v : ℂ) • pauliX) ρ S a = table ρ v S a := by
    intro S a
    simp only [tableG, table, effectG, effect, askG_X]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun S a => by rw [h3, e]⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun S a => by rw [h3, e]⟩

lemma allLocal_iff_G (N : ℕ) (v : ℝ) : AllLocal N v ↔ AllLocalG N ((v : ℂ) • pauliX) := by
  simp only [AllLocal, AllLocalG, isStory_iff]

/-- The noisy spin observable at angle `φ` to `Z`: `v (cos φ Z + sin φ X)`. -/
noncomputable def tilt (φ v : ℝ) : Matrix Bool Bool ℂ :=
  (v : ℂ) • ((Real.cos φ : ℂ) • pauliZ + (Real.sin φ : ℂ) • pauliX)

/-- The critical visibility `v_*^φ(N)` for the sharp `Z` and `v (cos φ Z + sin φ X)`. -/
noncomputable def vstarAng (φ : ℝ) (N : ℕ) : ℝ :=
  sSup {v | 0 ≤ v ∧ v ≤ 1 ∧ AllLocalG N (tilt φ v)}

/-! ### Products over the places, some of the places -/

/-- The tensor product of one-place matrices. -/
def prodOp {N : ℕ} (M : Fin N → Matrix Bool Bool ℂ) : Matrix (Ans N) (Ans N) ℂ :=
  Matrix.of fun y y' => ∏ i, M i (y i) (y' i)

/-- `w` at the places `e 0, e 1, …` and `c` at the others. -/
noncomputable def put {m N : ℕ} (e : Fin m → Fin N) (w : Ans m) (c : Ans N) : Ans N :=
  Function.extend e w c

/-- The reduced state (partial trace) at the places `e 0, …, e (m-1)`: the answers `c` of the other
places are the same in row and column and are summed over. (`c` is held at `false` on the kept
places, so that each choice for the others is counted once.) -/
noncomputable def reduced {m N : ℕ} (e : Fin m → Fin N) (ρ : Matrix (Ans N) (Ans N) ℂ) :
    Matrix (Ans m) (Ans m) ℂ :=
  Matrix.of fun w w' => ∑ c : Ans N, if (∀ j, c (e j) = false) then ρ (put e w c) (put e w' c) else 0

/-- The marginal of a weight on all `2N` answers at the places `e 0, …, e (m-1)`. -/
def marg {m N : ℕ} (e : Fin m → Fin N) (P : Ans N → Ans N → ℝ) (w u : Ans m) : ℝ :=
  ∑ z, ∑ x, if (fun j => z (e j)) = w ∧ (fun j => x (e j)) = u then P z x else 0

end OneStory
