import LPos
import LKernel

/-! # C5: the limit `N → ∞`, along an ultrafilter -/

open Finset Filter Topology
open scoped ComplexConjugate

namespace OneStory

/-- **The local statement.** For large `N`, a score whose weight on the support of `ψ` lies between
`1` and `√N` has a form bounded below by a positive constant. -/
theorem local_lower {τ R : ℝ} (hτ : 0 < τ) (hR : τ < R) (hR2 : R < Real.pi / 2) :
    ∃ N0 : ℕ, ∀ N ≥ N0, ∀ (f : Ans N → Ans N → ℝ) (ψ : Ans N → ℝ), Loc τ N f ψ →
      Real.exp (-R) * Real.cos R / 2 ≤ form (τ / N) f ψ := by
  by_contra hcon
  push Not at hcon
  choose n hn f ψ hloc hlt using hcon
  set Λ : ℕ → Word → ℝ := fun j => LN (τ / n j) (f j) (ψ j) with hΛ
  have hcos : 0 < Real.cos R := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hR2⟩
  have hc : 0 < Real.exp (-R) * Real.cos R := by positivity
  have hb : ∀ j w, |Λ j w| ≤ τ ^ wlen w := by
    intro j w
    have := LN_lengths (hloc j) (wlen w) {w} (by simp)
    simpa using this
  set U : Ultrafilter ℕ := hyperfilter ℕ with hU
  have hUt : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hex : ∀ w, ∃ l, Tendsto (fun j => Λ j w) U (𝓝 l) := by
    intro w
    obtain ⟨l, -, hl⟩ := (isCompact_Icc : IsCompact (Set.Icc (-(τ ^ wlen w)) (τ ^ wlen w))).ultrafilter_le_nhds'
      (U.map fun j => Λ j w) (by
        rw [Ultrafilter.mem_map]
        exact Filter.univ_mem' fun j => abs_le.1 (hb j w))
    exact ⟨l, hl⟩
  choose L hL using hex
  have hW : WordFun τ L := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h1 : Tendsto (fun j => Λ j []) U (𝓝 1) := by
        have : (fun j => Λ j []) = fun _ => (1 : ℝ) := funext fun j => LN_one (hloc j) _
        rw [this]; exact tendsto_const_nhds
      exact tendsto_nhds_unique (hL []) h1
    · intro w
      have h1 : (fun j => Λ j w.reverse) = fun j => Λ j w :=
        funext fun j => LN_rev _ (hloc j).score w
      have := hL w.reverse
      rw [h1] at this
      exact tendsto_nhds_unique this (hL w)
    · intro p
      have h1 : Tendsto (fun j => (ip (Λ j) p p).re) U (𝓝 (ip L p p).re) := by
        apply (Complex.continuous_re.tendsto _).comp
        unfold ip Finsupp.sum
        refine tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun β _ => ?_
        exact ((Complex.continuous_ofReal.tendsto _).comp (hL _)).const_mul _
      set C := ∑ α ∈ p.support, ∑ β ∈ p.support, ‖p α‖ * ‖p β‖ *
        (τ ^ (wlen α + wlen β) * (wlen α * wlen β)) with hC
      have h2 : Tendsto (fun j => -(C * (√(n j : ℝ))⁻¹)) U (𝓝 0) := by
        have h3 : Tendsto (fun j => (n j : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono hn tendsto_id)
        have h4 := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h3)).const_mul C
        have h5 := h4.neg
        rw [mul_zero, neg_zero] at h5
        exact h5.mono_left hUt
      exact le_of_tendsto_of_tendsto' h2 h1 fun j => LN_pos (hloc j) p
    · intro J T hT
      refine le_of_tendsto' (x := (U : Filter ℕ)) (f := fun j => ∑ w ∈ T, τ⁻¹ ^ wlen w * |Λ j w|)
        (tendsto_finsetSum _ fun w _ => ((hL w).abs).const_mul _)
        fun j => LN_letters (hloc j) J T hT
    · intro k T hT
      refine le_of_tendsto' (x := (U : Filter ℕ)) (f := fun j => ∑ w ∈ T, |Λ j w|)
        (tendsto_finsetSum _ fun w _ => (hL w).abs)
        fun j => LN_lengths (hloc j) k T hT
  have hlow := exp_sum_lower hτ hR hR2 (mom L) (mom_zero hW) (abs_mom_le hW)
    (fun K s hs => poly_nonneg hW hτ hs K)
  have hT : Tendsto (fun j => ∑' k : ℕ, mom (Λ j) k / k.factorial) U
      (𝓝 (∑' k : ℕ, mom L k / k.factorial)) := by
    refine tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial τ)
      (fun k => (tendsto_finsetSum _ fun w _ => hL w).div_const _)
      (Filter.Eventually.of_forall fun j k => ?_)
    rw [norm_div, Real.norm_eq_abs, Real.norm_natCast]
    gcongr
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (LN_lengths (hloc j) k _ fun _ hw => mem_ofLen.1 hw)
  have hle := le_of_tendsto' hT fun j => by
    have := (hlt j).le
    rwa [form_eq (hloc j)] at this
  linarith

/-- The same without the two normalisations. -/
theorem local_lower_scaled {τ R : ℝ} (hτ : 0 < τ) (hR : τ < R) (hR2 : R < Real.pi / 2) :
    ∃ N0 : ℕ, ∀ N ≥ N0, ∀ (f : Ans N → Ans N → ℝ) (ψ : Ans N → ℝ) (m : ℝ), 0 < m → IsScore f →
      (∀ z, ψ z ≠ 0 → m ≤ coef f ∅ z ∧ coef f ∅ z ≤ m * √N) →
      Real.exp (-R) * Real.cos R / 2 * ∑ z, coef f ∅ z * ψ z ^ 2 ≤ form (τ / N) f ψ := by
  obtain ⟨N0, h0⟩ := local_lower hτ hR hR2
  refine ⟨N0 + 1, fun N hN f ψ m hm hf hs => ?_⟩
  set S := ∑ z, coef f ∅ z * ψ z ^ 2 with hS
  have hnn : ∀ z, 0 ≤ coef f ∅ z * ψ z ^ 2 := fun z =>
    mul_nonneg (coef_empty_nonneg hf.nonneg z) (sq_nonneg _)
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun z (_ : z ∈ univ) => hnn z) with h | h
  · have hψ : ∀ z, ψ z = 0 := by
      intro z
      by_contra hz
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hnn z).1 h.symm z (mem_univ z)
      have h2 := (hs z hz).1
      have : 0 < coef f ∅ z * ψ z ^ 2 := mul_pos (by linarith) (by positivity)
      linarith
    rw [← hS] at h
    rw [← h, mul_zero]
    simp [form, hψ]
  · rw [← hS] at h
    have hcoef : ∀ T z, coef (fun z x => m⁻¹ * f z x) T z = m⁻¹ * coef f T z := by
      intro T z
      simp only [coef, mul_assoc, ← Finset.mul_sum]
      ring
    have hq : √(m / S) ^ 2 = m / S := Real.sq_sqrt (by positivity)
    have hloc : Loc τ N (fun z x => m⁻¹ * f z x) (fun z => √(m / S) * ψ z) := by
      refine ⟨by omega, hτ, ⟨fun z x => mul_nonneg (by positivity) (hf.nonneg z x), fun S T z hT => ?_⟩,
        fun z hz => ?_, ?_⟩
      · rw [hcoef, hcoef, hf.indep _ _ _ hT]
      · have h1 := hs z (right_ne_zero_of_mul hz)
        rw [hcoef]
        constructor
        · rw [← div_eq_inv_mul, one_le_div hm]; exact h1.1
        · rw [← div_eq_inv_mul, div_le_iff₀ hm]; linarith [h1.2]
      · have : ∀ z, coef (fun z x => m⁻¹ * f z x) ∅ z * (√(m / S) * ψ z) ^ 2 =
            S⁻¹ * (coef f ∅ z * ψ z ^ 2) := by
          intro z
          rw [hcoef, mul_pow, hq]; field_simp
        simp only [this]
        rw [← Finset.mul_sum, ← hS, inv_mul_cancel₀ h.ne']
    have h1 := h0 N (by omega) _ _ hloc
    have h2 : form (τ / N) (fun z x => m⁻¹ * f z x) (fun z => √(m / S) * ψ z) =
        S⁻¹ * form (τ / N) f ψ := by
      unfold form
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [hcoef]
      have : m⁻¹ * √(m / S) ^ 2 = S⁻¹ := by rw [hq]; field_simp
      linear_combination ((τ / N) ^ T.card * coef f T z * (ψ z * ψ (flip z T))) * this
    rw [h2, ← div_eq_inv_mul, le_div_iff₀ h] at h1
    exact h1

end OneStory
