import UMono
import LUpper

/-! # Part (a): nonlocal states when `∑ arctan v_i ≥ π/2` -/

open Finset Matrix
open scoped ComplexOrder

namespace OneStoryU

open OneStory

variable {N : ℕ}

/-- With an LHV model the score `∏ z_i - 2 ∏ (z_i + x_i)/2` has average between `-1` and `1`. -/
lemma storyV_scoreU {ρ : Matrix (Ans N) (Ans N) ℂ} {v : Fin N → ℝ} {P : Ans N → Ans N → ℝ}
    (h : IsStoryV ρ v P) : ‖∑ S, ∑ a, (cU S a : ℂ) * tableV ρ v S a‖ ≤ 1 := by
  have e : ∑ S, ∑ a, (cU S a : ℂ) * tableV ρ v S a =
      ((∑ z, ∑ x, P z x * ∑ S, cU S (seen S z x) : ℝ) : ℂ) := by
    simp only [← h.tables, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 1
    have e1 : ∀ S : Finset (Fin N), ∑ a, cU S a * (∑ z, ∑ x, if seen S z x = a then P z x else 0) =
        ∑ z, ∑ x, P z x * cU S (seen S z x) := by
      intro S
      simp only [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_ite_eq]
      simp [mul_comm]
    rw [Finset.sum_congr rfl fun S _ => e1 S, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← h.total]
  refine Finset.sum_le_sum fun z _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_of_nonneg (h.nonneg z x)]
  exact mul_le_of_le_one_right (h.nonneg z x) (scoreU_abs z x)

/-- A product operator. -/
def prodOp (A : Fin N → Matrix Bool Bool ℂ) : Matrix (Ans N) (Ans N) ℂ :=
  Matrix.of fun y y' => ∏ i, A i (y i) (y' i)

lemma sum_effectV (v : Fin N → ℝ) (S : Finset (Fin N)) :
    ∑ a, (allsgn a : ℂ) • effectV v S a =
      Matrix.of fun y y' => ∏ i, (if i ∈ S then ((v i : ℂ) • pauliX) (y i) (y' i)
        else pauliZ (y i) (y' i)) := by
  ext y y'
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, effectV, Matrix.of_apply, allsgn, Complex.ofReal_prod,
    ← Finset.prod_mul_distrib]
  rw [sum_prod_place
    (fun i b => (sgn b : ℂ) * (if i ∈ S then askX (v i) b else askZ b) (y i) (y' i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S
  · simp only [hS, ite_true, askX_apply]
    by_cases h : y i = y' i <;> simp [h, pauliX, sgn] <;> ring
  · simp only [hS, ite_false, askZ_apply]
    cases y i <;> cases y' i <;> simp [pauliZ, sgn]

lemma sum_cU_tableV (ρ : Matrix (Ans N) (Ans N) ℂ) (v : Fin N → ℝ) :
    ∑ S, ∑ a, (cU S a : ℂ) * tableV ρ v S a =
      (ρ * prodOp fun _ => pauliZ).trace -
        2 * (1 / 2) ^ N * (ρ * prodOp fun i => pauliZ + (v i : ℂ) • pauliX).trace := by
  have h1 : ∀ S : Finset (Fin N), ∑ a, (cU S a : ℂ) * tableV ρ v S a =
      ((if S = ∅ then 1 else 0) - 2 * (1 / 2) ^ N) *
        (ρ * ∑ a, (allsgn a : ℂ) • effectV v S a).trace := by
    intro S
    simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Finset.mul_sum, tableV, cU]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast
    split_ifs <;> push_cast <;> ring
  have h2 : ∑ S : Finset (Fin N), ∑ a, (allsgn a : ℂ) • effectV v S a =
      prodOp fun i => pauliZ + (v i : ℂ) • pauliX := by
    ext y y'
    rw [Matrix.sum_apply]
    simp only [sum_effectV, Matrix.of_apply, prodOp, sum_prod_set]
    exact Finset.prod_congr rfl fun i _ => by rw [Matrix.add_apply, add_comm]
  have h3 : ∑ a, (allsgn a : ℂ) • effectV v (∅ : Finset (Fin N)) a = prodOp fun _ => pauliZ := by
    rw [sum_effectV]; simp [prodOp]
  simp only [h1, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    mem_univ, ite_true, h3, ← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, h2]

lemma ghz_valV (u : ℂ) (A : Fin N → Matrix Bool Bool ℂ) :
    (vecMulVec (ghz N u) (star (ghz N u)) * prodOp A).trace =
      (1 / 2) ^ (N + 1) * (
        (∏ i, ∑ c, ∑ d, star (eY 1 c) * A i c d * eY 1 d) +
        u * (∏ i, ∑ c, ∑ d, star (eY 1 c) * A i c d * eY (-1) d) +
        star u * (∏ i, ∑ c, ∑ d, star (eY (-1) c) * A i c d * eY 1 d) +
        star u * u * (∏ i, ∑ c, ∑ d, star (eY (-1) c) * A i c d * eY (-1) d)) := by
  have hs : ∀ s t : ℂ, (∏ i, ∑ c, ∑ d, star (eY s c) * A i c d * eY t d) =
      ∑ y' : Ans N, ∑ y : Ans N,
        (∏ i, star (eY s (y' i))) * (∏ i, A i (y' i) (y i)) * ∏ i, eY t (y i) := by
    intro s t
    simp only [← Finset.prod_mul_distrib]
    have : ∀ y' : Ans N, ∑ y : Ans N, ∏ i, star (eY s (y' i)) * A i (y' i) (y i) * eY t (y i) =
        ∏ i, ∑ d, star (eY s (y' i)) * A i (y' i) d * eY t d := by
      intro y'
      rw [sum_prod_place (fun i d => star (eY s (y' i)) * A i (y' i) d * eY t d)]
      simp
    simp only [this]
    rw [sum_prod_place (fun i c => ∑ d, star (eY s c) * A i c d * eY t d)]
    simp
  have hr : ((√((1 / 2) ^ (N + 1)) : ℝ) : ℂ) * ((√((1 / 2) ^ (N + 1)) : ℝ) : ℂ) =
      (1 / 2) ^ (N + 1) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  simp only [hs, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, prodOp,
    Matrix.of_apply, Pi.star_apply, ← hr]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [ghz, star_mul', star_add, star_prod, Complex.star_def, Complex.conj_ofReal, map_prod]
  ring

/-- **Nonlocal states, algebraic form.** -/
theorem no_storyV_of_norm (hN : N ≠ 0) (v : Fin N → ℝ)
    (h : 1 < ‖(1 : ℂ) - 2 * (1 / 2) ^ N * ∏ i, (1 + v i * Complex.I)‖) :
    ∃ ρ : Matrix (Ans N) (Ans N) ℂ, IsState ρ ∧ ¬ ∃ P, IsStoryV ρ v P := by
  haveI : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
  have hz : ∏ _i : Fin N, (0 : ℂ) = 0 := by simp [hN]
  have hcard : ∏ _i : Fin N, (2 : ℂ) = 2 ^ N := by simp
  set p : ℂ := ∏ i, (1 + v i * Complex.I) with hp
  set w : ℂ := 1 - 2 * (1 / 2) ^ N * p with hw
  have hw0 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < ‖w‖).ne'
  set u : ℂ := w / ‖w‖ with hu
  have hww : star w * w = (‖w‖ : ℂ) * ‖w‖ := by
    have := Complex.conj_mul' w
    rw [Complex.star_def, this]; ring
  have huu : star u * u = 1 := by
    rw [hu, star_div₀, div_mul_div_comm, hww, Complex.star_def, Complex.conj_ofReal]
    field_simp
  have huw : star u * w + u * star w = 2 * ‖w‖ := by
    have this := hww
    rw [hu, star_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [Complex.star_def] at this
    field_simp
    linear_combination 2 * this
  have hpow : ((1 / 2 : ℂ)) ^ (N + 1) * 2 ^ N = 1 / 2 := by
    rw [pow_succ, mul_right_comm, ← mul_pow]; norm_num
  refine ⟨vecMulVec (ghz N u) (star (ghz N u)), ⟨posSemidef_vecMulVec_self_star _, ?_⟩, ?_⟩
  · have h1 : (prodOp fun _ => 1 : Matrix (Ans N) (Ans N) ℂ) = 1 := by
      ext y y'
      simp only [prodOp, Matrix.of_apply, Matrix.one_apply]
      by_cases hy : y = y'
      · subst hy; simp
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
        rw [if_neg hy, Finset.prod_eq_zero (mem_univ i)]; simp [hi]
    have := ghz_valV (N := N) u fun _ => 1
    beta_reduce at this
    rw [h1, Matrix.mul_one] at this
    rw [this]
    have g1 : ∀ s : ℂ, s * s = 1 → star s = s →
        ∑ c, ∑ d, star (eY s c) * (1 : Matrix Bool Bool ℂ) c d * eY s d = 2 := by
      intro s hs hc
      rw [Complex.star_def] at hc
      simp [eY, Matrix.one_apply, hc]
      linear_combination -(s * s) * Complex.I_mul_I + hs
    have g2 : ∀ s : ℂ, s * s = 1 → star s = s →
        ∑ c, ∑ d, star (eY s c) * (1 : Matrix Bool Bool ℂ) c d * eY (-s) d = 0 := by
      intro s hs hc
      rw [Complex.star_def] at hc
      simp [eY, Matrix.one_apply, hc]
      linear_combination (s * s) * Complex.I_mul_I - hs
    have g3 := g2 (-1) (by norm_num) (by simp)
    rw [neg_neg] at g3
    rw [g1 1 (by norm_num) (by simp), g1 (-1) (by norm_num) (by simp),
      g2 1 (by norm_num) (by simp), g3, hz, hcard, huu]
    linear_combination 2 * hpow
  · rintro ⟨P, hP⟩
    have h1 := storyV_scoreU hP
    rw [sum_cU_tableV, ghz_valV, ghz_valV] at h1
    have g1 : ∀ s t r : ℂ, star s = s → ∑ c, ∑ d, star (eY s c) * (pauliZ + r • pauliX) c d * eY t d =
        1 + s * t * (Complex.I * Complex.I) + r * (t - s) * Complex.I := by
      intro s t r hc
      rw [Complex.star_def] at hc
      simp [eY, pauliZ, pauliX, sgn, hc]
      linear_combination s * t * Complex.I_mul_I
    have g0 : ∀ s t : ℂ, star s = s → ∑ c, ∑ d, star (eY s c) * pauliZ c d * eY t d =
        1 + s * t * (Complex.I * Complex.I) := by
      intro s t hc
      have := g1 s t 0 hc
      rw [zero_smul, add_zero] at this
      rw [this]; ring
    have c1 : star (1 : ℂ) = 1 := by simp
    have c2 : star (-1 : ℂ) = -1 := by simp
    simp only [g0 _ _ c1, g0 _ _ c2, g1 _ _ _ c1, g1 _ _ _ c2, Complex.I_mul_I] at h1
    have e1 : (1 + 1 * 1 * -1 : ℂ) = 0 := by norm_num
    have e2 : (1 + -1 * -1 * -1 : ℂ) = 0 := by norm_num
    have e3 : (1 + 1 * -1 * -1 : ℂ) = 2 := by norm_num
    have e4 : (1 + -1 * 1 * -1 : ℂ) = 2 := by norm_num
    have e5 : ∀ i, (2 + (v i : ℂ) * (-1 - 1) * Complex.I) = 2 * star (1 + v i * Complex.I) := by
      intro i; simp [Complex.star_def]; ring
    have e6 : ∀ i, (2 + (v i : ℂ) * (1 - -1) * Complex.I) = 2 * (1 + v i * Complex.I) := by
      intro i; ring
    have hsp : ∏ i, star (1 + (v i : ℂ) * Complex.I) = star p := by rw [hp, star_prod]
    simp only [e1, e2, e3, e4, e5, e6, sub_self, mul_zero, zero_mul, add_zero, hz, zero_add,
      hcard, Finset.prod_mul_distrib, hsp, ← hp] at h1
    have hsw : star w = 1 - 2 * (1 / 2) ^ N * star p := by
      rw [hw]; simp [Complex.star_def]
    have key : (1 / 2 : ℂ) ^ (N + 1) * (u * 2 ^ N + star u * 2 ^ N) - 2 * (1 / 2) ^ N *
        ((1 / 2) ^ (N + 1) * (u * (2 ^ N * star p) + star u * (2 ^ N * p))) = ‖w‖ := by
      have : (1 / 2 : ℂ) ^ (N + 1) * (u * 2 ^ N + star u * 2 ^ N) - 2 * (1 / 2) ^ N *
        ((1 / 2) ^ (N + 1) * (u * (2 ^ N * star p) + star u * (2 ^ N * p))) =
          ((1 / 2 : ℂ) ^ (N + 1) * 2 ^ N) * (u * star w + star u * w) := by
        rw [hsw, hw]; ring
      rw [this, hpow, add_comm, huw]; ring
    simp only [one_div] at key h1
    rw [key, Complex.norm_real, norm_norm] at h1
    linarith

/-! ### The angles -/

lemma one_add_mul_I (v : ℝ) :
    (1 : ℂ) + v * Complex.I = (√(1 + v ^ 2) : ℝ) * Complex.exp ((Real.arctan v : ℝ) * Complex.I) := by
  have h0 : 0 < √(1 + v ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h1 : ((√(1 + v ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan,
    Real.sin_arctan]
  push_cast at h1 ⊢
  field_simp

lemma prod_one_add_mul_I (v : Fin N → ℝ) :
    ∏ i, ((1 : ℂ) + v i * Complex.I) =
      ((∏ i, √(1 + v i ^ 2) : ℝ) : ℂ) * Complex.exp ((∑ i, Real.arctan (v i) : ℝ) * Complex.I) := by
  simp only [one_add_mul_I, Finset.prod_mul_distrib, ← Complex.exp_sum]
  push_cast
  rw [Finset.sum_mul]

/-- The case of equality. No bound on the `v i` is needed. -/
theorem no_storyV_of_sum_eq (v : Fin N → ℝ) (h : ∑ i, Real.arctan (v i) = Real.pi / 2) :
    ∃ ρ : Matrix (Ans N) (Ans N) ℂ, IsState ρ ∧ ¬ ∃ P, IsStoryV ρ v P := by
  have hN : N ≠ 0 := by
    rintro rfl
    have := Real.pi_pos
    simp at h
    linarith
  refine no_storyV_of_norm hN v ?_
  set b : ℝ := 2 * (1 / 2) ^ N * ∏ i, √(1 + v i ^ 2) with hb
  have hb0 : 0 < b := by
    have : 0 < ∏ i, √(1 + v i ^ 2) :=
      Finset.prod_pos fun i _ => Real.sqrt_pos.2 (by positivity)
    positivity
  have e : (1 : ℂ) - 2 * (1 / 2) ^ N * ∏ i, (1 + v i * Complex.I) =
      ((1 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * Complex.I := by
    have hI : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      push_cast; exact Complex.exp_pi_div_two_mul_I
    rw [prod_one_add_mul_I, h, hI, hb]
    push_cast
    ring
  rw [e, Complex.norm_add_mul_I, Real.lt_sqrt (by norm_num)]
  have := pow_pos hb0 2
  linarith

/-- **Part (a).** If `v i ≥ 0` and `∑ arctan (v i) ≥ π/2`, some state has no LHV model. That
`N ≥ 2` follows from the hypothesis. -/
theorem nonlocal_of_sum_arctan (v : Fin N → ℝ) (h0 : ∀ i, 0 ≤ v i)
    (h : Real.pi / 2 ≤ ∑ i, Real.arctan (v i)) :
    ∃ ρ : Matrix (Ans N) (Ans N) ℂ, IsState ρ ∧ ¬ ∃ P, IsStoryV ρ v P := by
  have hc : ContinuousOn (fun s : ℝ => ∑ i, Real.arctan (s * v i)) (Set.Icc 0 1) :=
    Continuous.continuousOn (continuous_finsetSum _ fun i _ =>
      Real.continuous_arctan.comp (continuous_id.mul continuous_const))
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc zero_le_one hc
    (show Real.pi / 2 ∈ Set.Icc _ _ by
      constructor
      · simp; linarith [Real.pi_pos]
      · simpa using h)
  obtain ⟨ρ, hρ, hn⟩ := no_storyV_of_sum_eq (fun i => s * v i) he
  refine ⟨ρ, hρ, fun hP => hn (hasStoryV_mono (fun i => mul_nonneg hs.1 (h0 i)) (fun i => ?_) hP)⟩
  exact mul_le_of_le_one_left (h0 i) hs.2

end OneStoryU
