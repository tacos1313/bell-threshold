import SMain

/-! # B1: monotonicity in `v` -/

open Finset Matrix
open scoped ComplexOrder

namespace OneStory

variable {N : ℕ}

/-- Keep an answer with chance `(1+t)/2`, reverse it with chance `(1-t)/2`. -/
noncomputable def keep (t : ℝ) (b' b : Bool) : ℝ := if b' = b then (1 + t) / 2 else (1 - t) / 2

/-- `keep` at the places in `S`, no change elsewhere. -/
noncomputable def keepAt (t : ℝ) (S : Finset (Fin N)) (a' a : Ans N) : ℝ :=
  ∏ i, if i ∈ S then keep t (a' i) (a i) else if a' i = a i then 1 else 0

lemma effect_keep (t v : ℝ) (S : Finset (Fin N)) (a : Ans N) :
    effect (t * v) S a = ∑ a', (keepAt t S a' a : ℂ) • effect v S a' := by
  ext y y'
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  simp only [effect, Matrix.of_apply, keepAt, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [sum_prod_place (fun i b => (((if i ∈ S then keep t b (a i) else if b = a i then 1 else 0 : ℝ)) : ℂ)
    * (if i ∈ S then askX v b else askZ b) (y i) (y' i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S
  · simp only [hS, ite_true, askX_apply]
    cases a i <;> by_cases h : y i = y' i <;> simp [h, keep, sgn] <;> ring
  · simp only [hS, ite_false]
    cases a i <;> simp

lemma table_keep (ρ : Matrix (Ans N) (Ans N) ℂ) (t v : ℝ) (S : Finset (Fin N)) (a : Ans N) :
    table ρ (t * v) S a = ∑ a', (keepAt t S a' a : ℂ) * table ρ v S a' := by
  simp only [table, effect_keep, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]

/-- The story after reversing `X` answers at random. -/
noncomputable def shaken (t : ℝ) (P : Ans N → Ans N → ℝ) (z x : Ans N) : ℝ :=
  ∑ x', P z x' * keepAt t univ x' x

lemma keep_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (b b' : Bool) : 0 ≤ keep t b b' := by
  unfold keep; split_ifs <;> linarith

lemma sum_shaken (t : ℝ) (P : Ans N → Ans N → ℝ) (S : Finset (Fin N)) (a z : Ans N) :
    (∑ x, if seen S z x = a then shaken t P z x else 0) =
      ∑ x', P z x' * keepAt t S (seen S z x') a := by
  have e : ∀ x, (if seen S z x = a then shaken t P z x else 0) =
      ∑ x', P z x' * ∏ i, (if i ∈ S then (if x i = a i then 1 else 0) else
        (if z i = a i then 1 else 0)) * keep t (x' i) (x i) := by
    intro x
    have : (if seen S z x = a then shaken t P z x else 0) =
        (if seen S z x = a then (1 : ℝ) else 0) * shaken t P z x := by split_ifs <;> simp
    rw [this, seen_ind, zi, shaken, Finset.mul_sum, ← Finset.prod_mul_distrib]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.prod_mul_distrib (s := (univ : Finset (Fin N))), keepAt]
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
        (if z i = a i then 1 else 0)) * keep t (x' i) b), keepAt]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S
  · simp only [hS, ite_true, seen]
    cases a i <;> simp
  · simp only [hS, ite_false, seen]
    by_cases hz : z i = a i <;> cases x' i <;> simp [hz, keep] <;> ring

/-- **Lemma `lem:mono`.** A story at `v` gives one at `t v`, for `0 ≤ t ≤ 1`. -/
theorem isStory_shaken {ρ : Matrix (Ans N) (Ans N) ℂ} {v t : ℝ} {P : Ans N → Ans N → ℝ}
    (h : IsStory ρ v P) (h0 : 0 ≤ t) (h1 : t ≤ 1) : IsStory ρ (t * v) (shaken t P) where
  nonneg z x := Finset.sum_nonneg fun x' _ => mul_nonneg (h.nonneg z x')
    (Finset.prod_nonneg fun i _ => by simpa using keep_nonneg h0 h1 _ _)
  total := by
    rw [← h.total]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold shaken
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← Finset.mul_sum]
    simp only [keepAt, mem_univ, ite_true]
    rw [sum_prod_place (fun i b => keep t (x' i) b), Finset.prod_eq_one, mul_one]
    intro i _
    cases x' i <;> simp [keep] <;> ring
  tables S a := by
    rw [table_keep]
    simp only [← h.tables, sum_shaken, ← Complex.ofReal_mul]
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

/-- **Monotonicity.** -/
theorem hasStory_mono {ρ : Matrix (Ans N) (Ans N) ℂ} {v v' : ℝ} (h0 : 0 ≤ v') (h1 : v' ≤ v)
    (h : ∃ P, IsStory ρ v P) : ∃ P, IsStory ρ v' P := by
  obtain ⟨P, hP⟩ := h
  rcases eq_or_lt_of_le (h0.trans h1) with hv | hv
  · have : v' = v := by linarith
    exact ⟨P, this ▸ hP⟩
  · have := isStory_shaken hP (t := v' / v) (by positivity) ((div_le_one hv).2 h1)
    rw [div_mul_cancel₀ _ hv.ne'] at this
    exact ⟨_, this⟩

end OneStory
