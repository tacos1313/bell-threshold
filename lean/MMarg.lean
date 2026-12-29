import MMeans

/-! # The marginal of a story is a story of the reduced state -/

open Finset Matrix
open scoped ComplexOrder

namespace OneStory

variable {m N : ℕ}

lemma put_at {e : Fin m → Fin N} (he : Function.Injective e) (w : Ans m) (c : Ans N) (j : Fin m) :
    put e w c (e j) = w j := he.extend_apply _ _ _

lemma put_off {e : Fin m → Fin N} (w : Ans m) (c : Ans N) {k : Fin N} (hk : k ∉ Set.range e) :
    put e w c k = c k := Function.extend_apply' _ _ _ hk

lemma put_ext {e : Fin m → Fin N} (he : Function.Injective e) {w : Ans m} {c y : Ans N}
    (h1 : ∀ j, y (e j) = w j) (h2 : ∀ k, k ∉ Set.range e → y k = c k) : put e w c = y := by
  funext k
  by_cases hk : k ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hk
    rw [put_at he, h1]
  · rw [put_off _ _ hk, h2 k hk]

/-- A sum over all answers is a sum over the kept places and over the others. -/
lemma sum_put {M : Type*} [AddCommMonoid M] {e : Fin m → Fin N} (he : Function.Injective e)
    (f : Ans N → M) :
    ∑ y, f y = ∑ w : Ans m, ∑ c : Ans N, if (∀ j, c (e j) = false) then f (put e w c) else 0 := by
  simp only [← Finset.sum_filter]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun y _ => ⟨fun j => y (e j), put e (fun _ => false) y⟩)
    (fun p _ => put e p.1 p.2) ?_ (by simp) ?_ ?_ ?_
  · intro y _
    simp [put_at he]
  · intro y _
    exact put_ext he (fun _ => rfl) fun k hk => (put_off (fun _ => false) y hk).symm
  · rintro ⟨w, c⟩ hc
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hc
    have h1 : (fun j => put e w c (e j)) = w := funext fun j => put_at he _ _ _
    have h2 : put e (fun _ => false) (put e w c) = c :=
      put_ext he hc fun k hk => (put_off _ _ hk).symm
    simp only [h1, h2]
  · intro y _
    have : put e (fun j => y (e j)) (put e (fun _ => false) y) = y :=
      put_ext he (fun _ => rfl) fun k hk => (put_off (fun _ => false) y hk).symm
    simp only [this]

/-- Quantum means at the kept places can be read in the whole state. -/
lemma trace_reduced {e : Fin m → Fin N} (he : Function.Injective e) (ρ : Matrix (Ans N) (Ans N) ℂ)
    (M : Fin m → Matrix Bool Bool ℂ) :
    (reduced e ρ * prodOp M).trace = (ρ * prodOp (Function.extend e M fun _ => 1)).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [sum_put he]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [reduced, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : ∀ j, c (e j) = false
  swap
  · simp [hc]
  simp only [hc, implies_true, ite_true]
  refine Finset.sum_of_injOn (fun w' => put e w' c) ?_ (by simp) ?_ ?_
  · intro w1 _ w2 _ h
    funext j
    have := congrFun h (e j)
    simpa only [put_at he] using this
  · intro y' _ hy'
    have : ∃ k, k ∉ Set.range e ∧ y' k ≠ c k := by
      by_contra hne
      push Not at hne
      exact hy' ⟨fun j => y' (e j), by simp, put_ext he (fun _ => rfl) hne⟩
    obtain ⟨k, hk, hne⟩ := this
    simp only [prodOp, Matrix.of_apply]
    rw [Finset.prod_eq_zero (mem_univ k), mul_zero]
    rw [Function.extend_apply' _ _ _ hk, put_off _ _ hk, Matrix.one_apply_ne hne]
  · intro w' _
    congr 1
    simp only [prodOp, Matrix.of_apply]
    refine Fintype.prod_of_injective e he _ _ (fun k hk => ?_) fun j => ?_
    · rw [Function.extend_apply' _ _ _ hk, put_off _ _ hk, put_off _ _ hk, Matrix.one_apply_eq]
    · rw [he.extend_apply, put_at he, put_at he]

/-- Sums against the marginal. -/
lemma sum_marg (e : Fin m → Fin N) (P : Ans N → Ans N → ℝ) (F : Ans m → Ans m → ℝ) :
    ∑ w, ∑ u, marg e P w u * F w u =
      ∑ z, ∑ x, P z x * F (fun j => z (e j)) (fun j => x (e j)) := by
  simp only [marg, Finset.sum_mul]
  calc _ = ∑ w, ∑ z, ∑ u, ∑ x, (if (fun j => z (e j)) = w ∧ (fun j => x (e j)) = u then P z x else 0)
          * F w u := Finset.sum_congr rfl fun w _ => Finset.sum_comm
    _ = ∑ z, ∑ w, ∑ u, ∑ x, (if (fun j => z (e j)) = w ∧ (fun j => x (e j)) = u then P z x else 0)
          * F w u := Finset.sum_comm
    _ = ∑ z, ∑ w, ∑ x, ∑ u, (if (fun j => z (e j)) = w ∧ (fun j => x (e j)) = u then P z x else 0)
          * F w u := Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ w, ∑ u, (if (fun j => z (e j)) = w ∧ (fun j => x (e j)) = u then P z x else 0)
          * F w u := Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (fun j => z (e j)), Finset.sum_eq_single (fun j => x (e j))]
        · simp
        · intro u _ hu; simp [hu.symm]
        · simp
        · intro w _ hw; simp [hw.symm]
        · simp

/-- Means of the marginal. -/
theorem Means.marg {B : Matrix Bool Bool ℂ} {ρ : Matrix (Ans N) (Ans N) ℂ}
    {P : Ans N → Ans N → ℝ} (h : Means B ρ P) {e : Fin m → Fin N} (he : Function.Injective e) :
    Means B (reduced e ρ) (marg e P) := by
  intro α β γ
  rw [trace_reduced he]
  have := h (Function.extend e α fun _ => 1) (Function.extend e β fun _ => 0)
    (Function.extend e γ fun _ => 0)
  have e1 : (fun k => lin B (Function.extend e α (fun _ => 1) k) (Function.extend e β (fun _ => 0) k)
      (Function.extend e γ (fun _ => 0) k)) =
      Function.extend e (fun i => lin B (α i) (β i) (γ i)) fun _ => 1 := by
    funext k
    by_cases hk : k ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hk
      simp only [he.extend_apply]
    · have hk' : ¬ ∃ a, e a = k := hk
      simp only [Function.extend_apply' _ _ _ hk', lin]
      simp
  rw [e1] at this
  rw [← this]
  congr 1
  rw [meanP, sum_marg e P fun w u => ∏ i, (α i + β i * sgn (w i) + γ i * sgn (u i)), meanP]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  congr 1
  refine Fintype.prod_of_injective e he _ _ (fun k hk => ?_) fun j => ?_
  · have hk' : ¬ ∃ a, e a = k := hk
    simp [Function.extend_apply' _ _ _ hk']
  · simp only [he.extend_apply]

lemma marg_total (e : Fin m → Fin N) (P : Ans N → Ans N → ℝ) :
    ∑ w, ∑ u, marg e P w u = ∑ z, ∑ x, P z x := by
  simpa using sum_marg e P fun _ _ => 1

lemma marg_nonneg (e : Fin m → Fin N) {P : Ans N → Ans N → ℝ} (h : ∀ z x, 0 ≤ P z x)
    (w u : Ans m) : 0 ≤ marg e P w u :=
  Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact h z x; exact le_rfl]

/-- The marginal of a story at some of the places is a story of the reduced state. -/
theorem IsStoryG.marg {B : Matrix Bool Bool ℂ} {ρ : Matrix (Ans N) (Ans N) ℂ}
    {P : Ans N → Ans N → ℝ} (h : IsStoryG B ρ P) {e : Fin m → Fin N} (he : Function.Injective e) :
    IsStoryG B (reduced e ρ) (marg e P) :=
  ⟨marg_nonneg e h.nonneg, (marg_total e P).trans h.total, (h.means.marg he).tables⟩

/-- The reduced state is a state. (A check on the definition.) -/
theorem reduced_isState {ρ : Matrix (Ans N) (Ans N) ℂ} (h : IsState ρ) {e : Fin m → Fin N}
    (he : Function.Injective e) : IsState (reduced e ρ) where
  psd := by
    have : reduced e ρ = ∑ c : Ans N, if (∀ j, c (e j) = false) then
        ρ.submatrix (fun w => put e w c) (fun w => put e w c) else 0 := by
      ext w w'
      simp only [reduced, Matrix.of_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> simp
    rw [this]
    refine Matrix.posSemidef_sum _ fun c _ => ?_
    split_ifs
    · exact h.psd.submatrix _
    · exact Matrix.PosSemidef.zero
  trace_one := by
    have := trace_reduced he ρ fun _ => 1
    have e1 : Function.extend e (fun _ => (1 : Matrix Bool Bool ℂ)) (fun _ => 1) = fun _ => 1 := by
      funext k
      by_cases hk : k ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hk
        rw [he.extend_apply]
      · exact Function.extend_apply' _ _ _ hk
    rw [e1, prodOp_one, prodOp_one, mul_one, mul_one] at this
    rw [this, h.trace_one]

end OneStory
