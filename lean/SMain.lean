import SBasic

open Finset Matrix
open scoped ComplexOrder

namespace OneStory

variable {N : ℕ}

/-! ### The weights are never negative -/

lemma mean_abs_le {ρ : Matrix (Ans N) (Ans N) ℂ} (h : ρ.PosSemidef) {v : ℝ} (hv : 0 ≤ v)
    (S : Finset (Fin N)) (z : Ans N) : |mean ρ v S z| ≤ v ^ S.card := by
  unfold mean
  split_ifs with h0
  · simpa using pow_nonneg hv S.card
  · have hpos : 0 < pz ρ z + pz ρ (flip z S) :=
      lt_of_le_of_ne (add_nonneg (pz_nonneg h _) (pz_nonneg h _)) (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos, abs_mul, abs_of_nonneg (pow_nonneg hv S.card), div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_left (two_re_le h _ _) (pow_nonneg hv S.card)

lemma sum_pow_card (v : ℝ) : ∑ S : Finset (Fin N), v ^ S.card = (1 + v) ^ N := by
  have := Finset.sum_pow_mul_eq_add_pow v 1 (univ : Finset (Fin N))
  simp only [Finset.powerset_univ, one_pow, mul_one, Finset.card_univ, Fintype.card_fin] at this
  rw [this, add_comm]

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

lemma bracket_nonneg {ρ : Matrix (Ans N) (Ans N) ℂ} (h : ρ.PosSemidef) {v : ℝ} (hv : 0 ≤ v)
    (hN : (1 + v) ^ N ≤ 2) (z x : Ans N) :
    0 ≤ 1 + ∑ S ∈ univ.erase (∅ : Finset (Fin N)), mean ρ v S z * ∏ i ∈ S, sgn (x i) := by
  have h1 : |∑ S ∈ univ.erase (∅ : Finset (Fin N)), mean ρ v S z * ∏ i ∈ S, sgn (x i)|
      ≤ ∑ S ∈ univ.erase (∅ : Finset (Fin N)), v ^ S.card := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
    rw [abs_mul, Finset.abs_prod]
    simpa [abs_sgn] using mean_abs_le h hv S z
  have h2 := Finset.add_sum_erase univ (fun S : Finset (Fin N) => v ^ S.card) (mem_univ ∅)
  rw [sum_pow_card] at h2
  simp only [Finset.card_empty, pow_zero] at h2
  have := (abs_le.1 h1).1
  linarith

theorem story_nonneg {ρ : Matrix (Ans N) (Ans N) ℂ} (h : ρ.PosSemidef) {v : ℝ} (hv : 0 ≤ v)
    (hN : (1 + v) ^ N ≤ 2) (z x : Ans N) : 0 ≤ story ρ v z x :=
  mul_nonneg (pz_nonneg h z) (mul_nonneg (by positivity) (bracket_nonneg h hv hN z x))

/-! ### The weights written as one sum over all sets -/

/-- `p(z) m_S(z)`, with the empty set included. -/
noncomputable def cf (ρ : Matrix (Ans N) (Ans N) ℂ) (v : ℝ) (S : Finset (Fin N)) (z : Ans N) : ℝ :=
  pz ρ z * mean ρ v S z

lemma cf_empty (ρ : Matrix (Ans N) (Ans N) ℂ) (v : ℝ) (z : Ans N) : cf ρ v ∅ z = pz ρ z := by
  unfold cf mean
  rw [flip_empty]
  split_ifs with h0
  · have : pz ρ z = 0 := by linarith
    simp [this]
  · have : pz ρ z ≠ 0 := fun h => h0 (by simp [h])
    have e : (ρ z z).re = pz ρ z := rfl
    rw [e]; field_simp; simp; try ring

/-- The product of the `X` answers in `T`, times `2^(-N)`, as a product over all places. -/
lemma chi_eq (T : Finset (Fin N)) (x : Ans N) :
    (1 / 2 : ℝ) ^ N * ∏ i ∈ T, sgn (x i) = ∏ i, if i ∈ T then sgn (x i) / 2 else 1 / 2 := by
  have h1 : ∏ i ∈ T, sgn (x i) = ∏ i, if i ∈ T then sgn (x i) else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have h2 : (1 / 2 : ℝ) ^ N = ∏ _i : Fin N, (1 / 2 : ℝ) := by simp
  rw [h1, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma story_eq (ρ : Matrix (Ans N) (Ans N) ℂ) (v : ℝ) (z x : Ans N) :
    story ρ v z x =
      ∑ T : Finset (Fin N), cf ρ v T z * ∏ i, if i ∈ T then sgn (x i) / 2 else 1 / 2 := by
  rw [← Finset.add_sum_erase univ _ (mem_univ (∅ : Finset (Fin N))), cf_empty]
  simp only [← chi_eq, story, Finset.prod_empty, mul_one, mul_add, Finset.mul_sum, cf]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

/-- Sums over all answers of a product over places. -/
lemma sum_prod_place {R : Type*} [CommRing R] (g : Fin N → Bool → R) :
    ∑ x : Ans N, ∏ i, g i (x i) = ∏ i, (g i true + g i false) := by
  rw [← Fintype.prod_sum]
  simp

/-- The weights add up to the trace. -/
theorem story_total (ρ : Matrix (Ans N) (Ans N) ℂ) (v : ℝ) :
    ∑ z, ∑ x, story ρ v z x = ∑ z, pz ρ z := by
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [story_eq]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single ∅]
  · rw [cf_empty, sum_prod_place (fun i b => if i ∈ (∅ : Finset (Fin N)) then sgn b / 2 else 1 / 2)]
    rw [Finset.prod_eq_one, mul_one]
    intro i _
    simp only [Finset.notMem_empty, ite_false]
    norm_num
  · intro T _ hT
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hT
    rw [sum_prod_place (fun i b => if i ∈ T then sgn b / 2 else 1 / 2),
      Finset.prod_eq_zero (mem_univ i), mul_zero]
    simp only [hi, sgn, ite_true]
    norm_num
  · simp

/-! ### Every table comes back -/

/-- The `Z` places show the answers `a`. -/
def zi (S : Finset (Fin N)) (a z : Ans N) : ℝ := ∏ i, if i ∈ S then 1 else if z i = a i then 1 else 0

/-- What a set `T` contributes to the table `S`: zero unless `T ⊆ S`. -/
noncomputable def K (S T : Finset (Fin N)) (a : Ans N) : ℝ :=
  ∏ i, if i ∈ S then (if i ∈ T then sgn (a i) / 2 else 1 / 2) else (if i ∈ T then 0 else 1)

lemma K_eq_zero {S T : Finset (Fin N)} (h : ¬ T ⊆ S) (a : Ans N) : K S T a = 0 := by
  obtain ⟨i, hT, hS⟩ := Finset.not_subset.1 h
  exact Finset.prod_eq_zero (mem_univ i) (by simp [hT, hS])

lemma seen_ind (S : Finset (Fin N)) (a z x : Ans N) :
    (if seen S z x = a then (1 : ℝ) else 0) =
      zi S a z * ∏ i, if i ∈ S then (if x i = a i then 1 else 0) else 1 := by
  rw [zi, ← Finset.prod_mul_distrib]
  by_cases h : seen S z x = a
  · rw [if_pos h, Finset.prod_eq_one]
    intro i _
    have := congrFun h i
    by_cases hi : i ∈ S <;> simp_all [seen]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    refine (Finset.prod_eq_zero (mem_univ i) ?_).symm
    by_cases hS : i ∈ S <;> simp_all [seen]

lemma story_marginal (ρ : Matrix (Ans N) (Ans N) ℂ) (v : ℝ) (S : Finset (Fin N)) (a : Ans N) :
    (∑ z, ∑ x, if seen S z x = a then story ρ v z x else 0) =
      ∑ T, K S T a * ∑ z, zi S a z * cf ρ v T z := by
  have key : ∀ z, (∑ x, if seen S z x = a then story ρ v z x else 0) =
      ∑ T, K S T a * (zi S a z * cf ρ v T z) := by
    intro z
    have e : ∀ x, (if seen S z x = a then story ρ v z x else 0) =
        ∑ T, (zi S a z * cf ρ v T z) *
          ∏ i, (if i ∈ S then (if x i = a i then 1 else 0) else 1) *
            (if i ∈ T then sgn (x i) / 2 else 1 / 2) := by
      intro x
      have : (if seen S z x = a then story ρ v z x else 0) =
          (if seen S z x = a then (1 : ℝ) else 0) * story ρ v z x := by split_ifs <;> simp
      rw [this, seen_ind, story_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.prod_mul_distrib]; ring
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.mul_sum, mul_comm, sum_prod_place (fun i b =>
      (if i ∈ S then (if b = a i then (1 : ℝ) else 0) else 1) *
        (if i ∈ T then sgn b / 2 else 1 / 2)), K]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> cases a i <;> simp [hS, hT, sgn] <;> norm_num
  simp only [key]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

lemma table_eq (ρ : Matrix (Ans N) (Ans N) ℂ) (v : ℝ) (S : Finset (Fin N)) (a : Ans N) :
    table ρ v S a =
      ∑ T, (K S T a : ℂ) * ((v : ℂ) ^ T.card * ∑ y, (zi S a y : ℂ) * ρ y (flip y T)) := by
  have e : table ρ v S a =
      ∑ y, ∑ T : Finset (Fin N), ρ y (flip y T) * effect v S a (flip y T) y := by
    unfold table
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun y _ => sum_flip y fun y' => ρ y y' * effect v S a y' y
  rw [e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hv : (v : ℂ) ^ T.card = ∏ i, if i ∈ T then (v : ℂ) else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have : effect v S a (flip y T) y = (K S T a : ℂ) * ((v : ℂ) ^ T.card * (zi S a y : ℂ)) := by
    rw [hv, K, zi, effect]
    simp only [Matrix.of_apply, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
      cases hy : y i <;> cases ha : a i <;>
      simp [hS, hT, hy, askX_apply, askZ_apply, flip, sgn] <;> ring
  rw [this]; ring

lemma zi_flip {S T : Finset (Fin N)} (h : T ⊆ S) (a z : Ans N) : zi S a (flip z T) = zi S a z := by
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S
  · simp [hS]
  · have : i ∉ T := fun hT => hS (h hT)
    simp [hS, flip, this]

/-- `p(z) m_T(z) + p(z') m_T(z') = v^|T| (ρ(z,z') + ρ(z',z))`, also when the denominator is `0`. -/
lemma cf_pair {ρ : Matrix (Ans N) (Ans N) ℂ} (h : ρ.PosSemidef) (v : ℝ) (T : Finset (Fin N))
    (z : Ans N) :
    ((cf ρ v T z + cf ρ v T (flip z T) : ℝ) : ℂ) =
      (v : ℂ) ^ T.card * (ρ z (flip z T) + ρ (flip z T) z) := by
  have hre : (ρ (flip z T) z).re = (ρ z (flip z T)).re := by
    rw [entry_conj h (flip z T) z]; simp
  have hs : ρ z (flip z T) + ρ (flip z T) z = ((2 * (ρ z (flip z T)).re : ℝ) : ℂ) := by
    rw [entry_conj h (flip z T) z]
    exact Complex.add_conj _
  rw [hs, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  congr 1
  unfold cf mean
  rw [flip_flip, hre, add_comm (pz ρ (flip z T)) (pz ρ z)]
  split_ifs with h0
  · have := two_re_le h z (flip z T)
    rw [h0] at this
    have h1 := abs_nonpos_iff.1 this
    rw [h1]; simp
  · rw [← add_mul, mul_div_cancel₀ _ h0]

lemma sum_cf {ρ : Matrix (Ans N) (Ans N) ℂ} (h : ρ.PosSemidef) (v : ℝ) {S T : Finset (Fin N)}
    (hT : T ⊆ S) (a : Ans N) :
    ((∑ z, zi S a z * cf ρ v T z : ℝ) : ℂ) =
      (v : ℂ) ^ T.card * ∑ y, (zi S a y : ℂ) * ρ y (flip y T) := by
  have h1 : (∑ z, zi S a z * cf ρ v T z) + (∑ z, zi S a z * cf ρ v T z) =
      ∑ z, zi S a z * (cf ρ v T z + cf ρ v T (flip z T)) := by
    nth_rw 2 [← sum_comp_flip T]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [zi_flip hT]; ring
  have h2 : (∑ y, (zi S a y : ℂ) * ρ y (flip y T)) + (∑ y, (zi S a y : ℂ) * ρ y (flip y T)) =
      ∑ y, (zi S a y : ℂ) * (ρ y (flip y T) + ρ (flip y T) y) := by
    nth_rw 2 [← sum_comp_flip T]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [zi_flip hT, flip_flip]; ring
  have h3 : ((∑ z, zi S a z * (cf ρ v T z + cf ρ v T (flip z T)) : ℝ) : ℂ) =
      (v : ℂ) ^ T.card * ∑ y, (zi S a y : ℂ) * (ρ y (flip y T) + ρ (flip y T) y) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Complex.ofReal_mul, cf_pair h]; ring
  rw [← h1, ← h2, Complex.ofReal_add] at h3
  linear_combination h3 / 2

/-- Every table comes back, for every `v` and every positive matrix. -/
theorem story_tables {ρ : Matrix (Ans N) (Ans N) ℂ} (h : ρ.PosSemidef) (v : ℝ)
    (S : Finset (Fin N)) (a : Ans N) :
    ((∑ z, ∑ x, if seen S z x = a then story ρ v z x else 0 : ℝ) : ℂ) = table ρ v S a := by
  rw [story_marginal, table_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hT : T ⊆ S
  · rw [Complex.ofReal_mul, sum_cf h v hT]
  · simp [K_eq_zero hT]

/-! ### Claim A -/

/-- **Claim A, with the construction.** If `(1+v)^N ≤ 2`, the stated weights are one story. -/
theorem story_isStory {ρ : Matrix (Ans N) (Ans N) ℂ} (hρ : IsState ρ) {v : ℝ} (hv : 0 ≤ v)
    (hN : (1 + v) ^ N ≤ 2) : IsStory ρ v (story ρ v) where
  nonneg := story_nonneg hρ.psd hv hN
  total := by
    rw [story_total]
    have := congrArg Complex.re hρ.trace_one
    simpa [Matrix.trace, pz] using this
  tables := story_tables hρ.psd v

/-- **Claim A.** If `(1+v)^N ≤ 2`, every joint state of `N` places has one story. -/
theorem one_story_exists (N : ℕ) (v : ℝ) (hv : 0 ≤ v) (hN : (1 + v) ^ N ≤ 2)
    (ρ : Matrix (Ans N) (Ans N) ℂ) (hρ : IsState ρ) : ∃ P, IsStory ρ v P :=
  ⟨_, story_isStory hρ hv hN⟩

/-- The same in terms of sharpness `s = √(1 - v²)`: if `1 - s ≤ (ln 2)²/(2N²)`, about `0.24/N²`,
every joint state has one story. -/
theorem one_story_of_sharpness (N : ℕ) (hN : 0 < N) (v : ℝ) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hs : 1 - √(1 - v ^ 2) ≤ (Real.log 2) ^ 2 / (2 * N ^ 2))
    (ρ : Matrix (Ans N) (Ans N) ℂ) (hρ : IsState ρ) : ∃ P, IsStory ρ v P := by
  refine one_story_exists N v hv ?_ ρ hρ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0 : 0 ≤ 1 - v ^ 2 := by nlinarith
  have hsq := Real.sq_sqrt h0
  have hs0 := Real.sqrt_nonneg (1 - v ^ 2)
  have hv2 : v ^ 2 ≤ (Real.log 2 / N) ^ 2 := by
    have e : (Real.log 2 / N) ^ 2 = 2 * ((Real.log 2) ^ 2 / (2 * N ^ 2)) := by field_simp
    rw [e]
    nlinarith [sq_nonneg (1 - √(1 - v ^ 2))]
  have hvl : v ≤ Real.log 2 / N := le_of_sq_le_sq hv2 (by positivity)
  have h1 : (1 + v) ^ N ≤ Real.exp v ^ N :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp v]) N
  refine h1.trans ?_
  rw [← Real.exp_nat_mul]
  have h2 : (N : ℝ) * v ≤ Real.log 2 := by
    rw [le_div_iff₀ hN'] at hvl; linarith
  calc Real.exp (N * v) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h2
    _ = 2 := Real.exp_log (by norm_num)

end OneStory
