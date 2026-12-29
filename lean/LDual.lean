import SMain

/-! # B2, B3: if every nonnegative score has a nonnegative form, every state has a story -/

open Finset Matrix
open scoped ComplexOrder MatrixOrder

namespace OneStory

variable {N : ℕ}

/-- `f_S(z)`: the mean over `x` of `f(z,x) x_S`. -/
noncomputable def coef (f : Ans N → Ans N → ℝ) (S : Finset (Fin N)) (z : Ans N) : ℝ :=
  (1 / 2) ^ N * ∑ x, f z x * ∏ i ∈ S, sgn (x i)

/-- A nonnegative score: `f_S(z)` does not depend on the `z_i` with `i ∈ S` (equation `eq:gen`). -/
structure IsScore (f : Ans N → Ans N → ℝ) : Prop where
  nonneg : ∀ z x, 0 ≤ f z x
  indep : ∀ S T z, T ⊆ S → coef f S (flip z T) = coef f S z

lemma IsScore.symm {f : Ans N → Ans N → ℝ} (h : IsScore f) (S : Finset (Fin N)) (z : Ans N) :
    coef f S (flip z S) = coef f S z := h.indep S S z (Finset.Subset.refl S)

/-- The form `⟨ψ, M_f(v) ψ⟩`. -/
noncomputable def form (v : ℝ) (f : Ans N → Ans N → ℝ) (ψ : Ans N → ℝ) : ℝ :=
  ∑ z, ∑ S : Finset (Fin N), v ^ S.card * coef f S z * (ψ z * ψ (flip z S))

/-- The function of all `2N` answers that belongs to a combination of table entries. -/
def ofTables (c : Finset (Fin N) → Ans N → ℝ) (z x : Ans N) : ℝ := ∑ S, c S (seen S z x)

lemma ind_char (S T : Finset (Fin N)) (a z : Ans N) :
    (1 / 2 : ℝ) ^ N * ∑ x, (if seen S z x = a then (1 : ℝ) else 0) * ∏ i ∈ T, sgn (x i) =
      zi S a z * K S T a := by
  have e : ∀ x, (1 / 2 : ℝ) ^ N * ((if seen S z x = a then (1 : ℝ) else 0) * ∏ i ∈ T, sgn (x i)) =
      zi S a z * ∏ i, (if i ∈ S then (if x i = a i then 1 else 0) else 1) *
            (if i ∈ T then sgn (x i) / 2 else 1 / 2) := by
    intro x
    rw [seen_ind, Finset.prod_mul_distrib, ← chi_eq]; ring
  rw [Finset.mul_sum]
  simp only [e]
  rw [← Finset.mul_sum, sum_prod_place (fun i b =>
      (if i ∈ S then (if b = a i then (1 : ℝ) else 0) else 1) *
        (if i ∈ T then sgn b / 2 else 1 / 2)), K]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> cases a i <;> simp [hS, hT, sgn] <;> norm_num

lemma coef_ofTables (c : Finset (Fin N) → Ans N → ℝ) (T : Finset (Fin N)) (z : Ans N) :
    coef (ofTables c) T z = ∑ S, ∑ a, c S a * (zi S a z * K S T a) := by
  have e : ∀ x, ofTables c z x = ∑ S, ∑ a, c S a * (if seen S z x = a then (1 : ℝ) else 0) := by
    intro x; simp [ofTables]
  simp only [coef, e, Finset.sum_mul, ← ind_char, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  ring

lemma coef_ofTables_flip (c : Finset (Fin N) → Ans N → ℝ) (T T' : Finset (Fin N)) (z : Ans N)
    (hT : T' ⊆ T) : coef (ofTables c) T (flip z T') = coef (ofTables c) T z := by
  simp only [coef_ofTables]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases h : T ⊆ S
  · rw [zi_flip (hT.trans h)]
  · rw [K_eq_zero h]; simp

lemma sum_table (ρ : Matrix (Ans N) (Ans N) ℂ) (v : ℝ) (c : Finset (Fin N) → Ans N → ℝ) :
    ∑ S, ∑ a, (c S a : ℂ) * table ρ v S a =
      ∑ y, ∑ T : Finset (Fin N), ((v ^ T.card * coef (ofTables c) T y : ℝ) : ℂ) * ρ y (flip y T) := by
  simp only [table_eq, coef_ofTables]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  have e1 : ∀ S : Finset (Fin N), ∑ a, ∑ T : Finset (Fin N), ∑ y, (c S a : ℂ) * ((K S T a : ℂ) *
      ((v : ℂ) ^ T.card * ((zi S a y : ℂ) * ρ y (flip y T)))) = ∑ y, ∑ T : Finset (Fin N), ∑ a, (v : ℂ) ^ T.card *
        ((c S a : ℂ) * ((zi S a y : ℂ) * (K S T a : ℂ))) * ρ y (flip y T) := by
    intro S
    rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := (univ : Finset (Ans N))) (t := (univ : Finset (Finset (Fin N))))]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]

/-- A nonnegative form is nonnegative on every positive matrix. -/
lemma re_sum_nonneg {ρ : Matrix (Ans N) (Ans N) ℂ} (h : ρ.PosSemidef) (v : ℝ)
    (f : Ans N → Ans N → ℝ) (hf : ∀ ψ, 0 ≤ form v f ψ) :
    0 ≤ (∑ y, ∑ T : Finset (Fin N), ((v ^ T.card * coef f T y : ℝ) : ℂ) * ρ y (flip y T)).re := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  subst hB
  have e : (∑ y, ∑ T : Finset (Fin N), ((v ^ T.card * coef f T y : ℝ) : ℂ) * (Bᴴ * B) y (flip y T)).re =
      ∑ k, (form v f (fun y => (B k y).re) + form v f (fun y => (B k y).im)) := by
    simp only [form, ← Finset.sum_add_distrib]
    rw [Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Complex.re_ofReal_mul, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.conjTranspose_apply, Complex.mul_re]
    ring
  rw [e]
  exact Finset.sum_nonneg fun k _ => add_nonneg (hf _) (hf _)

lemma table_real {ρ : Matrix (Ans N) (Ans N) ℂ} (h : ρ.PosSemidef) (v : ℝ)
    (S : Finset (Fin N)) (a : Ans N) : ((table ρ v S a).re : ℂ) = table ρ v S a := by
  rw [← story_tables h]; simp

lemma sum_table_empty {ρ : Matrix (Ans N) (Ans N) ℂ} (h : IsState ρ) (v : ℝ)
    (S : Finset (Fin N)) : ∑ a, table ρ v S a = 1 := by
  simp only [← story_tables h.psd, ← Complex.ofReal_sum]
  rw [Finset.sum_comm]
  have : ∀ z : Ans N, ∑ a, ∑ x, (if seen S z x = a then story ρ v z x else 0) =
      ∑ x, story ρ v z x := by
    intro z; rw [Finset.sum_comm]; simp
  simp only [this, story_total]
  have := congrArg Complex.re h.trace_one
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re] at this
  simp [pz, this]

/-- All tables of a weight on the `4^N` points. -/
noncomputable def tablesOf : (Ans N × Ans N → ℝ) →ₗ[ℝ] (Finset (Fin N) × Ans N → ℝ) where
  toFun P := fun p => ∑ z, ∑ x, if seen p.1 z x = p.2 then P (z, x) else 0
  map_add' P P' := by
    funext p
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  map_smul' r P := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp

/-- **Lemma `lem:dual`(a), the direction the proof needs.** -/
theorem stories_of_form_nonneg (v : ℝ)
    (h : ∀ f : Ans N → Ans N → ℝ, IsScore f → ∀ ψ, 0 ≤ form v f ψ)
    (ρ : Matrix (Ans N) (Ans N) ℂ) (hρ : IsState ρ) : ∃ P, IsStory ρ v P := by
  classical
  set t : Finset (Fin N) × Ans N → ℝ := fun p => (table ρ v p.1 p.2).re with ht
  by_cases hm : t ∈ tablesOf '' stdSimplex ℝ (Ans N × Ans N)
  · obtain ⟨P, ⟨hP0, hP1⟩, hPt⟩ := hm
    refine ⟨fun z x => P (z, x), fun z x => hP0 _, ?_, fun S a => ?_⟩
    · rw [← hP1, Fintype.sum_prod_type]
    · rw [← table_real hρ.psd]
      congr 1
      exact congrFun hPt (S, a)
  · exfalso
    have hcl : IsClosed (tablesOf (N := N) '' stdSimplex ℝ (Ans N × Ans N)) :=
      ((isCompact_stdSimplex ℝ _).image (LinearMap.continuous_of_finiteDimensional _)).isClosed
    have hcv : Convex ℝ (tablesOf (N := N) '' stdSimplex ℝ (Ans N × Ans N)) :=
      (convex_stdSimplex ℝ _).linear_image _
    obtain ⟨F, u, hFt, hFb⟩ := geometric_hahn_banach_point_closed hcv hcl hm
    have hF : ∀ y, F y = ∑ S, ∑ a, F (Pi.single (S, a) 1) * y (S, a) := by
      intro y
      have := LinearMap.pi_apply_eq_sum_univ (F : (Finset (Fin N) × Ans N → ℝ) →ₗ[ℝ] ℝ) y
      rw [Fintype.sum_prod_type] at this
      simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
      rw [this]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun a _ => ?_
      rw [mul_comm]
      congr 2
      funext p
      simp [Pi.single_apply, eq_comm]
    set c : Finset (Fin N) → Ans N → ℝ :=
      fun S a => F (Pi.single (S, a) 1) - if S = ∅ then u else 0 with hc
    have hscore : IsScore (ofTables c) := by
      refine ⟨fun z x => ?_, fun S T z hT => coef_ofTables_flip c S T z hT⟩
      have hv := hFb (tablesOf (Pi.single (z, x) 1)) ⟨_, single_mem_stdSimplex ℝ _, rfl⟩
      rw [hF] at hv
      have e : ∀ S a, tablesOf (N := N) (Pi.single (z, x) 1) (S, a) =
          if seen S z x = a then 1 else 0 := by
        intro S a
        simp only [tablesOf, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
        rw [Finset.sum_eq_single z, Finset.sum_eq_single x]
        · simp
        · intro x' _ hx; simp [hx]
        · simp
        · intro z' _ hz; simp [hz]
        · simp
      simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ite_true] at hv
      simp only [ofTables, hc, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
      linarith
    have h1 := re_sum_nonneg hρ.psd v (ofTables c) (h _ hscore)
    rw [← sum_table] at h1
    have h2 : ∑ S, ∑ a, (c S a : ℂ) * table ρ v S a = ((F t - u : ℝ) : ℂ) := by
      have e : ∀ S, ∑ a, (c S a : ℂ) * table ρ v S a =
          ((∑ a, F (Pi.single (S, a) 1) * t (S, a) : ℝ) : ℂ) - (if S = ∅ then (u : ℂ) else 0) := by
        intro S
        have := sum_table_empty hρ v S
        simp only [hc, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, this,
          mul_one]
        congr 1
        · push_cast
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [ht, table_real hρ.psd]
        · split_ifs <;> simp
      simp only [e, Finset.sum_sub_distrib]
      rw [hF t]
      simp
    rw [h2, Complex.ofReal_re] at h1
    linarith

end OneStory
