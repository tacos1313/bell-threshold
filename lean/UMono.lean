import UDefs
import LMono

/-! # Monotonicity in each `v i` (Lemma 6(a) of the paper) -/

open Finset Matrix
open scoped ComplexOrder

namespace OneStoryU

open OneStory

variable {N : ℕ}

/-- Reverse the answer at each place `i` in `S` with chance `(1 - t i)/2`, no change elsewhere. -/
noncomputable def keepV (t : Fin N → ℝ) (S : Finset (Fin N)) (a' a : Ans N) : ℝ :=
  ∏ i, if i ∈ S then keep (t i) (a' i) (a i) else if a' i = a i then 1 else 0

lemma effectV_keep (t v : Fin N → ℝ) (S : Finset (Fin N)) (a : Ans N) :
    effectV (fun i => t i * v i) S a = ∑ a', (keepV t S a' a : ℂ) • effectV v S a' := by
  ext y y'
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  simp only [effectV, Matrix.of_apply, keepV, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [sum_prod_place (fun i b =>
    (((if i ∈ S then keep (t i) b (a i) else if b = a i then 1 else 0 : ℝ)) : ℂ)
    * (if i ∈ S then askX (v i) b else askZ b) (y i) (y' i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S
  · simp only [hS, ite_true, askX_apply]
    cases a i <;> by_cases h : y i = y' i <;> simp [h, keep, sgn] <;> ring
  · simp only [hS, ite_false]
    cases a i <;> simp

lemma tableV_keep (ρ : Matrix (Ans N) (Ans N) ℂ) (t v : Fin N → ℝ) (S : Finset (Fin N))
    (a : Ans N) :
    tableV ρ (fun i => t i * v i) S a = ∑ a', (keepV t S a' a : ℂ) * tableV ρ v S a' := by
  simp only [tableV, effectV_keep, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]

/-- Every table comes from the sharp one (`v = 1` everywhere) by reversing answers at random. -/
lemma tableV_sharp (ρ : Matrix (Ans N) (Ans N) ℂ) (v : Fin N → ℝ) (S : Finset (Fin N))
    (a : Ans N) : tableV ρ v S a = ∑ a', (keepV v S a' a : ℂ) * table ρ 1 S a' := by
  have := tableV_keep ρ v (fun _ => 1) S a
  simp only [mul_one, tableV_const] at this
  exact this

lemma sum_keepV (t : Fin N → ℝ) (S : Finset (Fin N)) (a' : Ans N) : ∑ a, keepV t S a' a = 1 := by
  simp only [keepV]
  rw [sum_prod_place (fun i b => if i ∈ S then keep (t i) (a' i) b else if a' i = b then 1 else 0),
    Finset.prod_eq_one]
  intro i _
  by_cases hS : i ∈ S
  · cases a' i <;> simp [hS, keep] <;> ring
  · cases a' i <;> simp [hS]

/-- The model after reversing `X` answers at random. -/
noncomputable def shakenV (t : Fin N → ℝ) (P : Ans N → Ans N → ℝ) (z x : Ans N) : ℝ :=
  ∑ x', P z x' * keepV t univ x' x

lemma sum_shakenV (t : Fin N → ℝ) (P : Ans N → Ans N → ℝ) (S : Finset (Fin N)) (a z : Ans N) :
    (∑ x, if seen S z x = a then shakenV t P z x else 0) =
      ∑ x', P z x' * keepV t S (seen S z x') a := by
  have e : ∀ x, (if seen S z x = a then shakenV t P z x else 0) =
      ∑ x', P z x' * ∏ i, (if i ∈ S then (if x i = a i then 1 else 0) else
        (if z i = a i then 1 else 0)) * keep (t i) (x' i) (x i) := by
    intro x
    have : (if seen S z x = a then shakenV t P z x else 0) =
        (if seen S z x = a then (1 : ℝ) else 0) * shakenV t P z x := by split_ifs <;> simp
    rw [this, seen_ind, zi, shakenV, Finset.mul_sum, ← Finset.prod_mul_distrib]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.prod_mul_distrib (s := (univ : Finset (Fin N))), keepV]
    simp only [mem_univ, ite_true]
    rw [mul_left_comm]
    refine congrArg₂ _ rfl ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hS : i ∈ S <;> simp [hS]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [sum_prod_place (fun i b => (if i ∈ S then (if b = a i then 1 else 0) else
        (if z i = a i then 1 else 0)) * keep (t i) (x' i) b), keepV]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S
  · simp only [hS, ite_true, seen]
    cases a i <;> simp
  · simp only [hS, ite_false, seen]
    by_cases hz : z i = a i <;> cases x' i <;> simp [hz, keep] <;> ring

/-- A model at `v` gives one at `t i * v i`, for `0 ≤ t i ≤ 1`. -/
theorem isStoryV_shaken {ρ : Matrix (Ans N) (Ans N) ℂ} {v t : Fin N → ℝ} {P : Ans N → Ans N → ℝ}
    (h : IsStoryV ρ v P) (h0 : ∀ i, 0 ≤ t i) (h1 : ∀ i, t i ≤ 1) :
    IsStoryV ρ (fun i => t i * v i) (shakenV t P) where
  nonneg z x := Finset.sum_nonneg fun x' _ => mul_nonneg (h.nonneg z x')
    (Finset.prod_nonneg fun i _ => by simpa using keep_nonneg (h0 i) (h1 i) _ _)
  total := by
    rw [← h.total]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold shakenV
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← Finset.mul_sum, sum_keepV, mul_one]
  tables S a := by
    rw [tableV_keep]
    simp only [← h.tables, sum_shakenV, ← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum]
    congr 1
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq]
    simp [mul_comm]

/-- **Lemma 6(a) of the paper (monotonicity in each `v i`).** -/
theorem hasStoryV_mono {ρ : Matrix (Ans N) (Ans N) ℂ} {v v' : Fin N → ℝ} (h0 : ∀ i, 0 ≤ v' i)
    (h1 : ∀ i, v' i ≤ v i) (h : ∃ P, IsStoryV ρ v P) : ∃ P, IsStoryV ρ v' P := by
  obtain ⟨P, hP⟩ := h
  have hv : ∀ i, 0 ≤ v i := fun i => (h0 i).trans (h1 i)
  have := isStoryV_shaken hP (t := fun i => v' i / v i) (fun i => div_nonneg (h0 i) (hv i))
    (fun i => div_le_one_of_le₀ (h1 i) (hv i))
  have e : (fun i => v' i / v i * v i) = v' := by
    funext i
    rcases eq_or_lt_of_le (hv i) with h | h
    · have h2 := h1 i
      have h3 := h0 i
      rw [← h] at h2 ⊢
      simp; linarith
    · exact div_mul_cancel₀ _ h.ne'
  rw [e] at this
  exact ⟨_, this⟩

/-! ### The tables are real and add to one -/

lemma tableV_real {ρ : Matrix (Ans N) (Ans N) ℂ} (h : ρ.PosSemidef) (v : Fin N → ℝ)
    (S : Finset (Fin N)) (a : Ans N) : ((tableV ρ v S a).re : ℂ) = tableV ρ v S a := by
  rw [tableV_sharp]
  simp only [← story_tables h, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]

lemma sum_tableV {ρ : Matrix (Ans N) (Ans N) ℂ} (h : ρ.trace = 1) (v : Fin N → ℝ)
    (S : Finset (Fin N)) : ∑ a, tableV ρ v S a = 1 := by
  have e : ∑ a, effectV v S a = 1 := by
    ext y y'
    rw [Matrix.sum_apply]
    simp only [effectV, Matrix.of_apply]
    rw [sum_prod_place (fun i b => (if i ∈ S then askX (v i) b else askZ b) (y i) (y' i))]
    have h1 : ∀ i, ((if i ∈ S then askX (v i) true else askZ true) (y i) (y' i) +
        (if i ∈ S then askX (v i) false else askZ false) (y i) (y' i)) =
        if y i = y' i then 1 else 0 := by
      intro i
      by_cases hS : i ∈ S
      · simp only [hS, ite_true, askX_apply]
        by_cases h : y i = y' i <;> simp [h, sgn] <;> ring
      · simp only [hS, ite_false, askZ_apply]
        cases y i <;> cases y' i <;> simp
    simp only [h1, Matrix.one_apply]
    by_cases hy : y = y'
    · subst hy; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
      rw [if_neg hy, Finset.prod_eq_zero (mem_univ i)]; simp [hi]
  simp only [tableV, ← Matrix.trace_sum, ← Matrix.mul_sum, e, Matrix.mul_one, h]

end OneStoryU
