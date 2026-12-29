import Mathlib

/-! # C2: the ending, by a Fourier integral against a positive kernel (no Herglotz) -/

open Finset MeasureTheory Filter Topology

namespace OneStory

lemma integral_cos_int (j : ℤ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (j * x) = if j = 0 then 2 * Real.pi else 0 := by
  split_ifs with h
  · subst h; simp
  · have hj : (j : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hj, integral_cos]
    have : (j : ℝ) * (2 * Real.pi) = ((2 * j : ℤ) : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_int_mul_pi]; simp

lemma integral_cos_cos (k n : ℕ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (k * x) * Real.cos (n * x) =
      if k = n then (if k = 0 then 2 * Real.pi else Real.pi) else 0 := by
  have e : ∀ x : ℝ, Real.cos (k * x) * Real.cos (n * x) =
      (1 / 2) * Real.cos (((k - n : ℤ) : ℝ) * x) + (1 / 2) * Real.cos (((k + n : ℤ) : ℝ) * x) := by
    intro x
    push_cast
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  simp only [e]
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos_int,
    integral_cos_int]
  by_cases h : k = n
  · subst h
    by_cases h0 : k = 0
    · subst h0; simp; ring
    · have : ((k : ℤ) + k) ≠ 0 := by omega
      simp [this, h0]
  · have h1 : ((k : ℤ) - n) ≠ 0 := by omega
    have h2 : ((k : ℤ) + n) ≠ 0 := by omega
    simp [h1, h2, h]

/-- The kernel `Re exp(R e^{ix})`. -/
noncomputable def ker (R x : ℝ) : ℝ := Real.exp (R * Real.cos x) * Real.cos (R * Real.sin x)

lemma ker_continuous (R : ℝ) : Continuous (ker R) := by unfold ker; fun_prop

lemma ker_hasSum (R x : ℝ) :
    HasSum (fun n : ℕ => R ^ n / n.factorial * Real.cos (n * x)) (ker R x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (R * Complex.exp (x * Complex.I))
  rw [← Complex.exp_eq_exp_ℂ] at h
  have h2 := Complex.hasSum_re h
  have e : (Complex.exp (R * Complex.exp (x * Complex.I))).re = ker R x := by
    rw [Complex.exp_re]
    simp [ker, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [e] at h2
  refine h2.congr_fun ?_ |> fun h => h
  intro n
  rw [mul_pow, ← Complex.exp_nat_mul]
  have : ((R : ℂ) ^ n * Complex.exp (n * (x * Complex.I)) / (n.factorial : ℂ)) =
      ((R ^ n / n.factorial : ℝ) : ℂ) * Complex.exp (((n * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring_nf
  rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Fourier coefficients of the kernel. -/
lemma integral_cos_ker {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (k * x) * ker R x =
      R ^ k / k.factorial * (if k = 0 then 2 * Real.pi else Real.pi) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := 2 * Real.pi)
    (F := fun (n : ℕ) (x : ℝ) => Real.cos (k * x) * (R ^ n / n.factorial * Real.cos (n * x)))
    (f := fun x => Real.cos (k * x) * ker R x)
    (fun n _ => R ^ n / n.factorial)
    (fun n => (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall fun x _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ R ^ n / n.factorial)]
      have h1 := Real.abs_cos_le_one (k * x)
      have h2 := Real.abs_cos_le_one (n * x)
      have h3 : 0 ≤ R ^ n / n.factorial := by positivity
      calc |Real.cos (k * x)| * (R ^ n / n.factorial * |Real.cos (n * x)|)
          ≤ 1 * (R ^ n / n.factorial * 1) := by gcongr
        _ = _ := by ring)
    (Filter.Eventually.of_forall fun x _ => Real.summable_pow_div_factorial R)
    (by simp)
    (Filter.Eventually.of_forall fun x _ => (ker_hasSum R x).mul_left _)
  have h2 := hasSum_single (f := fun n : ℕ => ∫ x in (0 : ℝ)..(2 * Real.pi),
    Real.cos (k * x) * (R ^ n / n.factorial * Real.cos (n * x))) k (by
      intro n hn
      have e : ∀ x : ℝ, Real.cos (k * x) * (R ^ n / n.factorial * Real.cos (n * x)) =
        R ^ n / n.factorial * (Real.cos (k * x) * Real.cos (n * x)) := fun x => by ring
      simp only [e]
      rw [intervalIntegral.integral_const_mul, integral_cos_cos, if_neg (Ne.symm hn), mul_zero])
  rw [h.unique h2]
  have e : ∀ x : ℝ, Real.cos (k * x) * (R ^ k / k.factorial * Real.cos (k * x)) =
    R ^ k / k.factorial * (Real.cos (k * x) * Real.cos (k * x)) := fun x => by ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, integral_cos_cos, if_pos rfl]

lemma ker_lower {R : ℝ} (h0 : 0 ≤ R) (h1 : R < Real.pi / 2) (x : ℝ) :
    Real.exp (-R) * Real.cos R ≤ ker R x := by
  have hc : 0 ≤ Real.cos R := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1.le⟩
  have h2 : Real.cos R ≤ Real.cos (R * Real.sin x) := by
    rw [← Real.cos_abs (R * Real.sin x)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 (Real.abs_sin_le_one x)
  have h3 : Real.exp (-R) ≤ Real.exp (R * Real.cos x) := by
    apply Real.exp_le_exp.2
    nlinarith [Real.neg_one_le_cos x]
  unfold ker
  gcongr

lemma tail_tendsto {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Tendsto (fun K : ℕ => 2 * (((K : ℝ) + 1) * (2 * K + 1) * ρ ^ (K + 1))) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (by rwa [abs_of_nonneg h0])).comp
    (tendsto_add_atTop_nat 1)
  have h4 := h.const_mul 4
  rw [mul_zero] at h4
  refine squeeze_zero (fun K => by positivity) (fun K => ?_) h4
  simp only [Function.comp_apply]
  push_cast
  have : 0 ≤ ρ ^ (K + 1) := by positivity
  have h5 : ((K : ℝ) + 1) * (2 * K + 1) ≤ 2 * (K + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) K]
  nlinarith [mul_le_mul_of_nonneg_right h5 this]

/-- **The ending.** -/
theorem exp_sum_lower {τ R : ℝ} (hτ : 0 < τ) (hR : τ < R) (hR2 : R < Real.pi / 2) (m : ℕ → ℝ)
    (h0 : m 0 = 1) (hm : ∀ k, |m k| ≤ τ ^ k)
    (hp : ∀ (K : ℕ) (s : ℂ), ‖s‖ ≤ τ⁻¹ →
      -(2 * ((K + 1) * (2 * K + 1) * (‖s‖ * τ) ^ (K + 1))) ≤
        1 + 2 * (∑ k ∈ Icc 1 K, (m k : ℂ) * s ^ k).re) :
    Real.exp (-R) * Real.cos R ≤ ∑' k, m k / k.factorial := by
  have hR0 : 0 < R := hτ.trans hR
  have hpi := Real.pi_pos
  set c := Real.exp (-R) * Real.cos R with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ Real.cos R := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hR2.le⟩
    positivity
  set e : ℕ → ℝ := fun K => 2 * (((K : ℝ) + 1) * (2 * K + 1) * (R⁻¹ * τ) ^ (K + 1)) with he
  have he0 : ∀ K, 0 ≤ e K := fun K => by positivity
  have hfin : ∀ K : ℕ, c ≤ ∑ k ∈ range (K + 1), m k / k.factorial + e K := by
    intro K
    set H : ℝ → ℝ := fun x => 1 + 2 * ∑ k ∈ Icc 1 K, m k * R⁻¹ ^ k * Real.cos (k * x) with hH
    have hHe : ∀ x, 0 ≤ H x + e K := by
      intro x
      have hn : ‖(R⁻¹ : ℂ) * Complex.exp (x * Complex.I)‖ = R⁻¹ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hR0.le]
      have := hp K ((R⁻¹ : ℂ) * Complex.exp (x * Complex.I))
        (by rw [hn]; exact inv_anti₀ hτ hR.le)
      rw [hn] at this
      have e1 : (∑ k ∈ Icc 1 K, (m k : ℂ) * ((R⁻¹ : ℂ) * Complex.exp (x * Complex.I)) ^ k).re =
          ∑ k ∈ Icc 1 K, m k * R⁻¹ ^ k * Real.cos (k * x) := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, ← Complex.exp_nat_mul]
        have : (m k : ℂ) * ((R⁻¹ : ℂ) ^ k * Complex.exp (k * (x * Complex.I))) =
            ((m k * R⁻¹ ^ k : ℝ) : ℂ) * Complex.exp (((k * x : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring_nf
        rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      rw [e1] at this
      simp only [hH, he]
      linarith
    have hHc : Continuous H := by simp only [hH]; fun_prop
    have hkc := ker_continuous R
    -- the two integrals
    have hI1 : ∫ x in (0 : ℝ)..(2 * Real.pi), (H x + e K) * c = (1 + e K) * c * (2 * Real.pi) := by
      have e1 : ∀ x, (H x + e K) * c = (1 + e K) * c +
          ∑ k ∈ Icc 1 K, (2 * m k * R⁻¹ ^ k * c) * Real.cos (k * x) := by
        intro x; simp only [hH, Finset.mul_sum, add_mul, Finset.sum_mul]
        rw [add_right_comm]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring
      simp only [e1]
      rw [intervalIntegral.integral_add (by simp)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_finsetSum
          (fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _),
        Finset.sum_eq_zero, intervalIntegral.integral_const]
      · simp; ring
      · intro k hk
        have := integral_cos_int k
        rw [if_neg (by simp at hk; omega)] at this
        push_cast at this
        rw [intervalIntegral.integral_const_mul, this, mul_zero]
    have hI2 : ∫ x in (0 : ℝ)..(2 * Real.pi), (H x + e K) * ker R x =
        (∑ k ∈ range (K + 1), m k / k.factorial + e K) * (2 * Real.pi) := by
      have e1 : ∀ x, (H x + e K) * ker R x = (1 + e K) * (Real.cos ((0 : ℕ) * x) * ker R x) +
          ∑ k ∈ Icc 1 K, (2 * m k * R⁻¹ ^ k) * (Real.cos (k * x) * ker R x) := by
        intro x; simp only [hH, Finset.mul_sum, add_mul, Finset.sum_mul]
        simp only [Nat.cast_zero, zero_mul, Real.cos_zero, one_mul]
        rw [add_right_comm]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring
      simp only [e1]
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_finsetSum
          (fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_cos_ker hR0.le]
      have e2 : ∀ k ∈ Icc 1 K, ∫ x in (0 : ℝ)..(2 * Real.pi),
          (2 * m k * R⁻¹ ^ k) * (Real.cos (k * x) * ker R x) =
            m k / k.factorial * (2 * Real.pi) := by
        intro k hk
        rw [intervalIntegral.integral_const_mul, integral_cos_ker hR0.le,
          if_neg (by simp at hk; omega)]
        have : R⁻¹ ^ k * R ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hR0.ne', one_pow]
        linear_combination (2 * m k * Real.pi / k.factorial) * this
      rw [Finset.sum_congr rfl e2, ← Finset.sum_mul]
      have e3 : ∑ k ∈ range (K + 1), m k / k.factorial =
          1 + ∑ k ∈ Icc 1 K, m k / k.factorial := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
        simp only [h0, Nat.factorial_zero, Nat.cast_one, div_one]
        congr 1
      rw [e3]
      simp
      ring
    have hle : ∫ x in (0 : ℝ)..(2 * Real.pi), (H x + e K) * c ≤
        ∫ x in (0 : ℝ)..(2 * Real.pi), (H x + e K) * ker R x := by
      apply intervalIntegral.integral_mono_on (by positivity)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
      intro x _
      exact mul_le_mul_of_nonneg_left (ker_lower hR0.le hR2 x) (hHe x)
    rw [hI1, hI2] at hle
    have := le_of_mul_le_mul_right hle (by positivity)
    nlinarith [mul_nonneg (he0 K) hc0]
  have hs : Summable fun k => m k / k.factorial := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial τ) fun k => ?_
    rw [norm_div, Real.norm_eq_abs, Real.norm_natCast]
    gcongr
    exact hm k
  have hlim : Tendsto (fun K : ℕ => ∑ k ∈ range (K + 1), m k / k.factorial + e K) atTop
      (𝓝 (∑' k, m k / k.factorial + 0)) := by
    refine Tendsto.add (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
      (tail_tendsto (by positivity) ?_)
    rw [inv_mul_lt_iff₀ hR0]; linarith
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim hfin

end OneStory
