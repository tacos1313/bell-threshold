import MParties

/-! # Corollary 3: a noisy spin observable at a fixed angle to the sharp `Z`

Post-processing with weight on `±Z` handles either sign of `cos φ`, so no reduction to `cos φ ≥ 0`
is needed. -/

open Finset Matrix Filter Topology
open scoped ComplexOrder

namespace OneStory

lemma one_le_sin_add {φ : ℝ} (hs : 0 < Real.sin φ) : 1 ≤ Real.sin φ + |Real.cos φ| := by
  have h := Real.sin_sq_add_cos_sq φ
  have hc := abs_nonneg (Real.cos φ)
  rw [← sq_abs (Real.cos φ)] at h
  nlinarith [mul_nonneg hs.le hc]

/-- **Corollary 3, first inequality.** -/
theorem angle_lower {φ : ℝ} (hs : 0 < Real.sin φ) (N : ℕ) :
    vstar N / (Real.sin φ + |Real.cos φ| * vstar N) ≤ vstarAng φ N := by
  set s := Real.sin φ
  set c := Real.cos φ
  set t := vstar N with ht
  have h0 : 0 ≤ t := vstar_nonneg N
  have h1 : t ≤ 1 := vstar_le_one N
  have hc0 : 0 ≤ |c| := abs_nonneg c
  have hc1 : |c| ≤ 1 := Real.abs_cos_le_one φ
  have hsc : 1 ≤ s + |c| := one_le_sin_add hs
  have hD : 0 < s + |c| * t := by positivity
  set v := t / (s + |c| * t) with hv
  have hvD : v * (s + |c| * t) = t := div_mul_cancel₀ _ hD.ne'
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ 1 := by
    rw [hv, div_le_one hD]
    nlinarith
  have hvc : v * |c| ≤ 1 := by nlinarith
  refine (allLocalG_tilt_iff φ N hv0 hv1).1 ?_
  have hl : |(1 - v * |c|)| + |v * c| ≤ 1 := by
    rw [abs_of_nonneg (by linarith), abs_mul, abs_of_nonneg hv0]
    linarith
  have h := ((allLocal_iff_G N t).1 (allLocal_vstar N)).redone hl
  have e : tilt φ v = ((1 - v * |c| : ℝ) : ℂ) • ((t : ℂ) • pauliX) + ((v * c : ℝ) : ℂ) • pauliZ := by
    have h2 : (1 - v * |c|) * t = v * s := by linarith
    have et : tilt φ v = (v : ℂ) • ((c : ℂ) • pauliZ + (s : ℂ) • pauliX) := rfl
    rw [smul_smul, ← Complex.ofReal_mul, h2, et]
    simp only [Complex.ofReal_mul]
    module
  rw [e]
  exact h

/-- **Corollary 3, second inequality.** -/
theorem angle_upper {φ : ℝ} (hs : 0 < Real.sin φ) (N : ℕ)
    (h : |Real.cos φ| * vstar N < Real.sin φ) :
    vstarAng φ N ≤ vstar N / (Real.sin φ - |Real.cos φ| * vstar N) := by
  set s := Real.sin φ
  set c := Real.cos φ
  obtain ⟨⟨h0, h1, hall⟩, -⟩ := vstarAng_isGreatest φ N
  set v := vstarAng φ N
  have hc0 : 0 ≤ |c| := abs_nonneg c
  have hs1 : s ≤ 1 := Real.sin_le_one φ
  have hD : 0 < 1 + v * |c| := by positivity
  have hl : |(1 + v * |c|)⁻¹| + |-(v * c) / (1 + v * |c|)| ≤ 1 := by
    rw [abs_div, abs_neg, abs_mul, abs_of_nonneg h0, abs_of_pos hD, abs_of_pos (inv_pos.2 hD),
      inv_eq_one_div, ← add_div, div_self hD.ne']
  have h2 := hall.redone hl
  have e : (((1 + v * |c|)⁻¹ : ℝ) : ℂ) • tilt φ v + ((-(v * c) / (1 + v * |c|) : ℝ) : ℂ) • pauliZ =
      ((v * s / (1 + v * |c|) : ℝ) : ℂ) • pauliX := by
    have e1 : -(v * c) / (1 + v * |c|) = -((1 + v * |c|)⁻¹ * (v * c)) := by ring
    have e2 : v * s / (1 + v * |c|) = (1 + v * |c|)⁻¹ * (v * s) := by ring
    have et : tilt φ v = (v : ℂ) • ((c : ℂ) • pauliZ + (s : ℂ) • pauliX) := rfl
    rw [e1, e2, et]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    module
  rw [e] at h2
  have hw0 : 0 ≤ v * s / (1 + v * |c|) := by positivity
  have hw1 : v * s / (1 + v * |c|) ≤ 1 := by
    rw [div_le_one hD]
    nlinarith [mul_nonneg h0 hc0]
  have h3 := (allLocal_iff N hw0 hw1).1 ((allLocal_iff_G N _).2 h2)
  rw [div_le_iff₀ hD] at h3
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **Corollary 3.** Given Theorem 1, `N v_*^φ(N) → π / (2 sin φ)`. -/
theorem angle_tendsto
    (main : Tendsto (fun N : ℕ => (N : ℝ) * vstar N) atTop (𝓝 (Real.pi / 2)))
    {φ : ℝ} (h0 : 0 < φ) (h1 : φ < Real.pi) :
    Tendsto (fun N : ℕ => (N : ℝ) * vstarAng φ N) atTop (𝓝 (Real.pi / (2 * Real.sin φ))) := by
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have z := (vstar_tendsto_zero main).const_mul |Real.cos φ|
  rw [mul_zero] at z
  have lo : Tendsto (fun N : ℕ => (N : ℝ) * vstar N / (Real.sin φ + |Real.cos φ| * vstar N)) atTop
      (𝓝 (Real.pi / (2 * Real.sin φ))) := by
    have := main.div (z.const_add (Real.sin φ)) (by simpa using hs.ne')
    rwa [add_zero, div_div] at this
  have hi : Tendsto (fun N : ℕ => (N : ℝ) * vstar N / (Real.sin φ - |Real.cos φ| * vstar N)) atTop
      (𝓝 (Real.pi / (2 * Real.sin φ))) := by
    have := main.div (z.const_sub (Real.sin φ)) (by simpa using hs.ne')
    rwa [sub_zero, div_div] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · refine Eventually.of_forall fun N => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (angle_lower hs N) (Nat.cast_nonneg _)
  · filter_upwards [z.eventually_lt_const hs] with N hN
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (angle_upper hs N hN) (Nat.cast_nonneg _)

end OneStory
