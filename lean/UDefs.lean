import SMain

/-! # Unequal visibilities: definitions

Party `i` has its own factor `v i`: it is asked the sharp `Z` or the noisy `v i * X`. States, answers
and `seen` are those of `onestory/SDefs.lean`; the effects, the tables and "has a story" are the same
with `v` replaced by `v i` at place `i`. For a constant `v` they are the old ones (`isStoryV_const`). -/

open Finset Matrix
open scoped ComplexOrder

namespace OneStoryU

open OneStory

-- `flip` means `OneStory.flip` (flipped answers), not the function of that name in core Lean
export OneStory (flip)

/-- The tensor product effect: places in `S` are asked `v i * X`, the rest are asked `Z`, and the
answers are `a`. -/
noncomputable def effectV {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) (a : Ans N) :
    Matrix (Ans N) (Ans N) ℂ :=
  Matrix.of fun y y' => ∏ i, (if i ∈ S then askX (v i) (a i) else askZ (a i)) (y i) (y' i)

/-- The quantum table (Born rule). -/
noncomputable def tableV {N : ℕ} (ρ : Matrix (Ans N) (Ans N) ℂ) (v : Fin N → ℝ)
    (S : Finset (Fin N)) (a : Ans N) : ℂ := (ρ * effectV v S a).trace

/-- `P` is an LHV model: a joint probability for all `2N` answers that gives back every table in
which each place is asked one of its two questions. -/
structure IsStoryV {N : ℕ} (ρ : Matrix (Ans N) (Ans N) ℂ) (v : Fin N → ℝ)
    (P : Ans N → Ans N → ℝ) : Prop where
  nonneg : ∀ z x, 0 ≤ P z x
  total : ∑ z, ∑ x, P z x = 1
  tables : ∀ (S : Finset (Fin N)) (a : Ans N),
    ((∑ z, ∑ x, if seen S z x = a then P z x else 0 : ℝ) : ℂ) = tableV ρ v S a

variable {N : ℕ}

/-! ### Constant `v` gives back the old definitions -/

theorem effectV_const (v : ℝ) (S : Finset (Fin N)) (a : Ans N) :
    effectV (fun _ => v) S a = effect v S a := rfl

theorem tableV_const (ρ : Matrix (Ans N) (Ans N) ℂ) (v : ℝ) (S : Finset (Fin N)) (a : Ans N) :
    tableV ρ (fun _ => v) S a = table ρ v S a := rfl

theorem isStoryV_const (ρ : Matrix (Ans N) (Ans N) ℂ) (v : ℝ) (P : Ans N → Ans N → ℝ) :
    IsStoryV ρ (fun _ => v) P ↔ IsStory ρ v P :=
  ⟨fun h => ⟨h.nonneg, h.total, h.tables⟩, fun h => ⟨h.nonneg, h.total, h.tables⟩⟩

/-! ### The table as a sum over sets -/

lemma tableV_eq (ρ : Matrix (Ans N) (Ans N) ℂ) (v : Fin N → ℝ) (S : Finset (Fin N)) (a : Ans N) :
    tableV ρ v S a =
      ∑ T, (K S T a : ℂ) * (((∏ i ∈ T, v i : ℝ) : ℂ) * ∑ y, (zi S a y : ℂ) * ρ y (flip y T)) := by
  have e : tableV ρ v S a =
      ∑ y, ∑ T : Finset (Fin N), ρ y (flip y T) * effectV v S a (flip y T) y := by
    unfold tableV
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun y _ => sum_flip y fun y' => ρ y y' * effectV v S a y' y
  rw [e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hv : ((∏ i ∈ T, v i : ℝ) : ℂ) = ∏ i, if i ∈ T then (v i : ℂ) else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Complex.ofReal_prod]
  have : effectV v S a (flip y T) y =
      (K S T a : ℂ) * (((∏ i ∈ T, v i : ℝ) : ℂ) * (zi S a y : ℂ)) := by
    rw [hv, K, zi, effectV]
    simp only [Matrix.of_apply, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
      cases hy : y i <;> cases ha : a i <;>
      simp [hS, hT, hy, askX_apply, askZ_apply, flip, sgn] <;> ring
  rw [this]; ring

/-- Equation (2) of the paper. The inner sum is `tr[ρ X^T ∏_{i ∉ S} |a_i⟩⟨a_i|]`. -/
theorem tableV_formula (ρ : Matrix (Ans N) (Ans N) ℂ) (v : Fin N → ℝ) (S : Finset (Fin N))
    (a : Ans N) :
    tableV ρ v S a = (1 / 2) ^ S.card * ∑ T ∈ S.powerset,
      ((∏ i ∈ T, v i : ℝ) : ℂ) * ((∏ i ∈ T, sgn (a i) : ℝ) : ℂ) *
        ∑ y, if (∀ i, i ∉ S → y i = a i) then ρ y (flip y T) else 0 := by
  have hz : ∀ y, zi S a y = if (∀ i, i ∉ S → y i = a i) then 1 else 0 := by
    intro y
    unfold zi
    split_ifs with h
    · refine Finset.prod_eq_one fun i _ => ?_
      by_cases hS : i ∈ S
      · simp [hS]
      · simp [hS, h i hS]
    · push Not at h
      obtain ⟨i, h1, h2⟩ := h
      exact Finset.prod_eq_zero (mem_univ i) (by simp [h1, h2])
  have hK : ∀ T ∈ S.powerset, K S T a = (1 / 2) ^ S.card * ∏ i ∈ T, sgn (a i) := by
    intro T hT
    rw [Finset.mem_powerset] at hT
    have h1 : ∏ i ∈ T, sgn (a i) = ∏ i, if i ∈ T then sgn (a i) else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    have h2 : (1 / 2 : ℝ) ^ S.card = ∏ i, if i ∈ S then (1 / 2 : ℝ) else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    rw [h1, h2, ← Finset.prod_mul_distrib, K]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ T
    · simp only [hi, hT hi, ite_true]; ring
    · by_cases hS : i ∈ S <;> simp [hi, hS]
  rw [tableV_eq, ← Finset.sum_subset (Finset.subset_univ S.powerset), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun T hT => ?_
    rw [hK T hT]
    have : ∑ y, (zi S a y : ℂ) * ρ y (flip y T) =
        ∑ y, if (∀ i, i ∉ S → y i = a i) then ρ y (flip y T) else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hz]; split_ifs <;> simp
    rw [this]
    push_cast
    ring
  · intro T _ hT
    rw [Finset.mem_powerset] at hT
    rw [K_eq_zero hT]; simp

end OneStoryU
