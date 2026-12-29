import LMono

/-! # A: the failing states (Theorem `thm:fail`) -/

open Finset Matrix
open scoped ComplexOrder

namespace OneStory

variable {N : ℕ}

lemma sum_prod_set {R : Type*} [CommRing R] (g h : Fin N → R) :
    ∑ S : Finset (Fin N), ∏ i, (if i ∈ S then g i else h i) = ∏ i, (g i + h i) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_ite]
  congr 1
  · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl

/-- The product of all answers. -/
def allsgn (a : Ans N) : ℝ := ∏ i, sgn (a i)

/-- The coefficients of the score `∏ z_i - 2 ∏ (z_i + x_i)/2`. -/
noncomputable def cU (S : Finset (Fin N)) (a : Ans N) : ℝ :=
  allsgn a * ((if S = ∅ then 1 else 0) - 2 * (1 / 2) ^ N)

lemma scoreU_eq (z x : Ans N) :
    ∑ S, cU S (seen S z x) = allsgn z - 2 * ∏ i, ((sgn (x i) + sgn (z i)) / 2) := by
  have h1 : ∀ S : Finset (Fin N), allsgn (seen S z x) =
      ∏ i, (if i ∈ S then sgn (x i) else sgn (z i)) := by
    intro S
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : i ∈ S <;> simp [seen, h]
  simp only [cU, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    mem_univ, ite_true, ← Finset.sum_mul]
  have h0 : allsgn (seen ∅ z x) = allsgn z := by simp [allsgn, seen]
  rw [h0]
  simp only [h1, sum_prod_set, Finset.prod_div_distrib]
  simp
  ring

lemma abs_allsgn (a : Ans N) : |allsgn a| = 1 := by
  simp [allsgn, Finset.abs_prod, abs_sgn]

lemma scoreU_abs (z x : Ans N) : |∑ S, cU S (seen S z x)| ≤ 1 := by
  rw [scoreU_eq]
  by_cases h : x = z
  · subst h
    have : ∏ i, ((sgn (x i) + sgn (x i)) / 2) = allsgn x :=
      Finset.prod_congr rfl fun i _ => by ring
    rw [this, show allsgn x - 2 * allsgn x = - allsgn x by ring, abs_neg, abs_allsgn]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [Finset.prod_eq_zero (mem_univ i), mul_zero, sub_zero, abs_allsgn]
    cases hx : x i <;> cases hz : z i <;> simp_all [sgn]

/-- In a story the score has average between `-1` and `1`. -/
lemma story_scoreU {ρ : Matrix (Ans N) (Ans N) ℂ} {v : ℝ} {P : Ans N → Ans N → ℝ}
    (h : IsStory ρ v P) : ‖∑ S, ∑ a, (cU S a : ℂ) * table ρ v S a‖ ≤ 1 := by
  have e : ∑ S, ∑ a, (cU S a : ℂ) * table ρ v S a =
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

/-! ### The operator of the score -/

/-- A product operator with the same factor at each place. -/
def powOp (A : Matrix Bool Bool ℂ) : Matrix (Ans N) (Ans N) ℂ :=
  Matrix.of fun y y' => ∏ i, A (y i) (y' i)

lemma sum_effect (v : ℝ) (S : Finset (Fin N)) :
    ∑ a, (allsgn a : ℂ) • effect v S a =
      Matrix.of fun y y' => ∏ i, (if i ∈ S then ((v : ℂ) • pauliX) (y i) (y' i)
        else pauliZ (y i) (y' i)) := by
  ext y y'
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, effect, Matrix.of_apply, allsgn, Complex.ofReal_prod,
    ← Finset.prod_mul_distrib]
  rw [sum_prod_place (fun i b => (sgn b : ℂ) * (if i ∈ S then askX v b else askZ b) (y i) (y' i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S
  · simp only [hS, ite_true, askX_apply]
    by_cases h : y i = y' i <;> simp [h, pauliX, sgn] <;> ring
  · simp only [hS, ite_false, askZ_apply]
    cases y i <;> cases y' i <;> simp [pauliZ, sgn]

lemma sum_cU_table (ρ : Matrix (Ans N) (Ans N) ℂ) (v : ℝ) :
    ∑ S, ∑ a, (cU S a : ℂ) * table ρ v S a =
      (ρ * powOp pauliZ).trace -
        2 * (1 / 2) ^ N * (ρ * powOp (pauliZ + (v : ℂ) • pauliX)).trace := by
  have h1 : ∀ S : Finset (Fin N), ∑ a, (cU S a : ℂ) * table ρ v S a =
      ((if S = ∅ then 1 else 0) - 2 * (1 / 2) ^ N) *
        (ρ * ∑ a, (allsgn a : ℂ) • effect v S a).trace := by
    intro S
    simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Finset.mul_sum, table, cU]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast
    split_ifs <;> push_cast <;> ring
  have h2 : ∑ S : Finset (Fin N), ∑ a, (allsgn a : ℂ) • effect v S a =
      powOp (pauliZ + (v : ℂ) • pauliX) := by
    ext y y'
    rw [Matrix.sum_apply]
    simp only [sum_effect, Matrix.of_apply, powOp, sum_prod_set]
    exact Finset.prod_congr rfl fun i _ => by rw [Matrix.add_apply, add_comm]
  have h3 : ∑ a, (allsgn a : ℂ) • effect v (∅ : Finset (Fin N)) a = powOp pauliZ := by
    rw [sum_effect]; simp [powOp]
  simp only [h1, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    mem_univ, ite_true, h3, ← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, h2]

/-! ### The state -/

/-- `(1, s i)`, not normalised. -/
noncomputable def eY (s : ℂ) (b : Bool) : ℂ := if b then s * Complex.I else 1

/-- The GHZ vector in the axes of the third direction. -/
noncomputable def ghz (N : ℕ) (u : ℂ) (y : Ans N) : ℂ :=
  (√((1 / 2) ^ (N + 1)) : ℂ) * (∏ i, eY 1 (y i) + u * ∏ i, eY (-1) (y i))

lemma ghz_val (u : ℂ) (A : Matrix Bool Bool ℂ) :
    (vecMulVec (ghz N u) (star (ghz N u)) * powOp A).trace =
      (1 / 2) ^ (N + 1) * (
        (∑ c, ∑ d, star (eY 1 c) * A c d * eY 1 d) ^ N +
        u * (∑ c, ∑ d, star (eY 1 c) * A c d * eY (-1) d) ^ N +
        star u * (∑ c, ∑ d, star (eY (-1) c) * A c d * eY 1 d) ^ N +
        star u * u * (∑ c, ∑ d, star (eY (-1) c) * A c d * eY (-1) d) ^ N) := by
  have hs : ∀ s t : ℂ, (∑ c, ∑ d, star (eY s c) * A c d * eY t d) ^ N =
      ∑ y' : Ans N, ∑ y : Ans N, (∏ i, star (eY s (y' i))) * (∏ i, A (y' i) (y i)) * ∏ i, eY t (y i) := by
    intro s t
    simp only [← Finset.prod_mul_distrib]
    have : ∀ y' : Ans N, ∑ y : Ans N, ∏ i, star (eY s (y' i)) * A (y' i) (y i) * eY t (y i) =
        ∏ i, ∑ d, star (eY s (y' i)) * A (y' i) d * eY t d := by
      intro y'
      rw [sum_prod_place (fun i d => star (eY s (y' i)) * A (y' i) d * eY t d)]
      simp
    simp only [this]
    rw [sum_prod_place (fun _ c => ∑ d, star (eY s c) * A c d * eY t d)]
    simp
  have hr : ((√((1 / 2) ^ (N + 1)) : ℝ) : ℂ) * ((√((1 / 2) ^ (N + 1)) : ℝ) : ℂ) = (1 / 2) ^ (N + 1) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  simp only [hs, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, powOp,
    Matrix.of_apply, Pi.star_apply, ← hr]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [ghz, star_mul', star_add, star_prod, Complex.star_def, Complex.conj_ofReal, map_prod]
  ring

/-- **Failing states, algebraic form.** -/
theorem no_story_of_norm (hN : N ≠ 0) (v : ℝ)
    (h : 1 < ‖(1 : ℂ) - 2 * (1 / 2) ^ N * (1 + v * Complex.I) ^ N‖) :
    ∃ ρ : Matrix (Ans N) (Ans N) ℂ, IsState ρ ∧ ¬ ∃ P, IsStory ρ v P := by
  set w : ℂ := 1 - 2 * (1 / 2) ^ N * (1 + v * Complex.I) ^ N with hw
  have hw0 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < ‖w‖).ne'
  set u : ℂ := w / ‖w‖ with hu
  have huu : star u * u = 1 := by
    have : star w * w = (‖w‖ : ℂ) * ‖w‖ := by
      have := Complex.conj_mul' w
      rw [Complex.star_def, this]; ring
    rw [hu, star_div₀, div_mul_div_comm, this, Complex.star_def, Complex.conj_ofReal]
    field_simp
  have huw : star u * w + u * star w = 2 * ‖w‖ := by
    have : star w * w = (‖w‖ : ℂ) * ‖w‖ := by
      have := Complex.conj_mul' w
      rw [Complex.star_def, this]; ring
    rw [hu, star_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [Complex.star_def] at this
    field_simp
    linear_combination 2 * this
  have hpow : ((1 / 2 : ℂ)) ^ (N + 1) * 2 ^ N = 1 / 2 := by
    rw [pow_succ, mul_right_comm, ← mul_pow]; norm_num
  refine ⟨vecMulVec (ghz N u) (star (ghz N u)), ⟨posSemidef_vecMulVec_self_star _, ?_⟩, ?_⟩
  · have h1 : (powOp 1 : Matrix (Ans N) (Ans N) ℂ) = 1 := by
      ext y y'
      simp only [powOp, Matrix.of_apply, Matrix.one_apply]
      by_cases hy : y = y'
      · subst hy; simp
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
        rw [if_neg hy, Finset.prod_eq_zero (mem_univ i)]; simp [hi]
    have := ghz_val (N := N) u 1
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
      g2 1 (by norm_num) (by simp), g3, zero_pow hN, huu]
    linear_combination 2 * hpow
  · rintro ⟨P, hP⟩
    have h1 := story_scoreU hP
    rw [sum_cU_table, ghz_val, ghz_val] at h1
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
    have e5 : (2 + (v : ℂ) * (-1 - 1) * Complex.I) = 2 * star (1 + v * Complex.I) := by
      simp [Complex.star_def]; ring
    have e6 : (2 + (v : ℂ) * (1 - -1) * Complex.I) = 2 * (1 + v * Complex.I) := by ring
    simp only [e1, e2, e3, e4, e5, e6, sub_self, mul_zero, zero_mul, add_zero, zero_pow hN, zero_add,
      mul_pow] at h1
    have hsw : star w = 1 - 2 * (1 / 2) ^ N * (star (1 + v * Complex.I)) ^ N := by
      rw [hw]; simp [Complex.star_def]
    have key : (1 / 2 : ℂ) ^ (N + 1) * (u * 2 ^ N + star u * 2 ^ N) - 2 * (1 / 2) ^ N *
        ((1 / 2) ^ (N + 1) * (u * (2 ^ N * star (1 + v * Complex.I) ^ N) +
          star u * (2 ^ N * (1 + v * Complex.I) ^ N))) = ‖w‖ := by
      have : (1 / 2 : ℂ) ^ (N + 1) * (u * 2 ^ N + star u * 2 ^ N) - 2 * (1 / 2) ^ N *
        ((1 / 2) ^ (N + 1) * (u * (2 ^ N * star (1 + v * Complex.I) ^ N) +
          star u * (2 ^ N * (1 + v * Complex.I) ^ N))) =
          ((1 / 2 : ℂ) ^ (N + 1) * 2 ^ N) * (u * star w + star u * w) := by
        rw [hsw, hw]; ring
      rw [this, hpow, add_comm, huw]; ring
    simp only [one_div] at key h1
    rw [key, Complex.norm_real, norm_norm] at h1
    linarith

/-- **Failing states, in terms of the angle.** -/
theorem no_story_of_angle (hN : N ≠ 0) {θ : ℝ} (hc : 0 < Real.cos θ)
    (h : Real.cos (N * θ) < ((2 * Real.cos θ) ^ N)⁻¹) :
    ∃ ρ : Matrix (Ans N) (Ans N) ℂ, IsState ρ ∧ ¬ ∃ P, IsStory ρ (Real.tan θ) P := by
  refine no_story_of_norm hN _ ?_
  set c : ℝ := 2 * ((2 * Real.cos θ) ^ N)⁻¹ with hcd
  have hcp : 0 < c := by positivity
  have h1 : (1 : ℂ) + (Real.tan θ : ℝ) * Complex.I =
      (Real.cos θ : ℂ)⁻¹ * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    have : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [Real.tan_eq_sin_div_cos]
    push_cast at this ⊢
    field_simp
  have h2 : (1 : ℂ) - 2 * (1 / 2) ^ N * (1 + (Real.tan θ : ℝ) * Complex.I) ^ N =
      ((1 - c * Real.cos (N * θ) : ℝ) : ℂ) + ((-(c * Real.sin (N * θ)) : ℝ) : ℂ) * Complex.I := by
    rw [h1, mul_pow, Complex.cos_add_sin_mul_I_pow, hcd]
    push_cast
    rw [mul_pow, one_div, inv_pow, inv_pow, mul_inv]
    ring
  rw [h2, Complex.norm_add_mul_I]
  rw [Real.lt_sqrt (by norm_num)]
  have h3 := Real.sin_sq_add_cos_sq (N * θ)
  have h4 : 2 * Real.cos (N * θ) < c := by rw [hcd]; linarith
  have h5 : (1 - c * Real.cos (N * θ)) ^ 2 + (-(c * Real.sin (N * θ))) ^ 2 =
      1 + c * (c - 2 * Real.cos (N * θ)) := by linear_combination c ^ 2 * h3
  rw [h5]
  have := mul_pos hcp (sub_pos.2 h4)
  linarith

/-- **Theorem `thm:fail`.** If `cos(Nθ) = (2 cos θ)^(-N)` with `0 < θ < π/(2N)`, then above
`t_N = tan θ` some state has no story. -/
theorem fail_above (hN : 2 ≤ N) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / (2 * N))
    (he : Real.cos (N * θ) = ((2 * Real.cos θ) ^ N)⁻¹) {v : ℝ} (hv : Real.tan θ < v) :
    ∃ ρ : Matrix (Ans N) (Ans N) ℂ, IsState ρ ∧ ¬ ∃ P, IsStory ρ v P := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  have hle : Real.pi / (2 * N) < Real.pi / 2 := by
    apply div_lt_div_of_pos_left hpi (by norm_num); linarith
  obtain ⟨θ', g1, g2, g3⟩ : ∃ θ', θ < θ' ∧ θ' ≤ Real.pi / (2 * N) ∧ Real.tan θ' ≤ v := by
    by_cases hc : Real.arctan v ≤ Real.pi / (2 * N)
    · refine ⟨Real.arctan v, ?_, hc, (Real.tan_arctan v).le⟩
      rw [← Real.arctan_tan (x := θ) (by linarith) (by linarith)]
      exact Real.arctan_strictMono hv
    · refine ⟨Real.pi / (2 * N), h1, le_rfl, ?_⟩
      have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (x := Real.pi / (2 * N)) (y := Real.arctan v)
        (by linarith) (Real.arctan_lt_pi_div_two v) (not_le.1 hc)
      rw [Real.tan_arctan] at this
      exact this.le
  have c0 : 0 < Real.cos θ' := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c1 : Real.cos θ' ≤ Real.cos θ :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) g1.le
  have hNθ : (N : ℝ) * θ' ≤ Real.pi / 2 := by
    calc (N : ℝ) * θ' ≤ N * (Real.pi / (2 * N)) := by gcongr
      _ = Real.pi / 2 := by field_simp
  have c2 : Real.cos (N * θ') < Real.cos (N * θ) := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
    apply mul_lt_mul_of_pos_left g1; linarith
  have c3 : ((2 * Real.cos θ) ^ N)⁻¹ ≤ ((2 * Real.cos θ') ^ N)⁻¹ := by gcongr
  obtain ⟨ρ, hρ, hn⟩ := no_story_of_angle (by omega) c0 (by linarith : Real.cos (N * θ') < _)
  refine ⟨ρ, hρ, fun h => hn (hasStory_mono ?_ g3 h)⟩
  exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)

/-- The angle `θ_N` of equation `eq:line` exists and is unique. -/
theorem angle_existsUnique (hN : 2 ≤ N) :
    ∃! θ : ℝ, 0 < θ ∧ θ < Real.pi / (2 * N) ∧ Real.cos (N * θ) = ((2 * Real.cos θ) ^ N)⁻¹ := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  have hle : Real.pi / (2 * N) < Real.pi / 2 := by
    apply div_lt_div_of_pos_left hpi (by norm_num); linarith
  have hp : 0 < Real.pi / (2 * N) := by positivity
  have hNp : (N : ℝ) * (Real.pi / (2 * N)) = Real.pi / 2 := by field_simp
  have hcos : ∀ θ ∈ Set.Icc 0 (Real.pi / (2 * N)), 0 < Real.cos θ := fun θ h =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩
  have hcont : ContinuousOn (fun θ : ℝ => Real.cos (N * θ) - ((2 * Real.cos θ) ^ N)⁻¹)
      (Set.Icc 0 (Real.pi / (2 * N))) := by
    have hq : ContinuousOn (fun θ : ℝ => (2 * Real.cos θ) ^ N) (Set.Icc 0 (Real.pi / (2 * N))) := by
      fun_prop
    refine ContinuousOn.sub (by fun_prop) (hq.inv₀ fun θ h => ?_)
    have := hcos θ h
    positivity
  have hanti : ∀ a ∈ Set.Icc 0 (Real.pi / (2 * N)), ∀ b ∈ Set.Icc 0 (Real.pi / (2 * N)), a < b →
      Real.cos (N * b) - ((2 * Real.cos b) ^ N)⁻¹ < Real.cos (N * a) - ((2 * Real.cos a) ^ N)⁻¹ := by
    intro a ha b hb hab
    have c0 := hcos b hb
    have c1 : Real.cos b ≤ Real.cos a :=
      Real.cos_le_cos_of_nonneg_of_le_pi ha.1 (by linarith [hb.2]) hab.le
    have c2 : Real.cos (N * b) < Real.cos (N * a) := by
      apply Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg (by linarith) ha.1)
      · have : (N : ℝ) * b ≤ N * (Real.pi / (2 * N)) := by gcongr; exact hb.2
        linarith
      · apply mul_lt_mul_of_pos_left hab; linarith
    have c3 : ((2 * Real.cos a) ^ N)⁻¹ ≤ ((2 * Real.cos b) ^ N)⁻¹ := by gcongr
    linarith
  have f0 : 0 < Real.cos (N * 0) - ((2 * Real.cos 0) ^ N)⁻¹ := by
    have : (1 : ℝ) < 2 ^ N := one_lt_pow₀ (by norm_num) (by omega)
    simp only [mul_zero, Real.cos_zero, mul_one]
    linarith [inv_lt_one_of_one_lt₀ this]
  have f1 : Real.cos (N * (Real.pi / (2 * N))) - ((2 * Real.cos (Real.pi / (2 * N))) ^ N)⁻¹ < 0 := by
    have := hcos _ ⟨hp.le, le_rfl⟩
    rw [hNp, Real.cos_pi_div_two, zero_sub, neg_lt_zero]
    positivity
  obtain ⟨θ, hθ, hz⟩ := intermediate_value_Icc' hp.le hcont ⟨f1.le, f0.le⟩
  simp only at hz
  have hθ0 : θ ≠ 0 := by rintro rfl; linarith
  have hθ1 : θ ≠ Real.pi / (2 * N) := by intro h; rw [h] at hz; linarith
  refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 (Ne.symm hθ0), lt_of_le_of_ne hθ.2 hθ1, by linarith⟩, ?_⟩
  rintro θ' ⟨g1, g2, g3⟩
  rcases lt_trichotomy θ' θ with h | h | h
  · have := hanti θ' ⟨g1.le, g2.le⟩ θ hθ h; linarith
  · exact h
  · have := hanti θ hθ θ' ⟨g1.le, g2.le⟩ h; linarith

/-- For `N ≥ 2`, some state has no story as soon as `v ≥ tan(π/(2N))`. -/
theorem fail_of_tan_le (hN : 2 ≤ N) {v : ℝ} (hv : Real.tan (Real.pi / (2 * N)) ≤ v) :
    ∃ ρ : Matrix (Ans N) (Ans N) ℂ, IsState ρ ∧ ¬ ∃ P, IsStory ρ v P := by
  obtain ⟨θ, ⟨h0, h1, he⟩, -⟩ := angle_existsUnique hN
  refine fail_above hN h0 h1 he (lt_of_lt_of_le ?_ hv)
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  have hle : Real.pi / (2 * N) < Real.pi / 2 := by
    apply div_lt_div_of_pos_left hpi (by norm_num); linarith
  exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) hle h1

end OneStory
