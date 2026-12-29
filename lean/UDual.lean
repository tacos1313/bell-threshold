import UMono
import LDual

/-! # Duality (Lemma 11(a) of the paper, the direction the proof needs)

`coef` and `IsScore` do not involve `v` and are those of `onestory-large/LDual.lean`. -/

open Finset Matrix
open scoped ComplexOrder MatrixOrder

namespace OneStoryU

open OneStory

variable {N : ℕ}

/-- The form `⟨ψ, M_f ψ⟩` at `v`, where `⟨z|M_f|z^S⟩ = (∏_{i ∈ S} v i) f_S(z)`. -/
noncomputable def formV (v : Fin N → ℝ) (f : Ans N → Ans N → ℝ) (ψ : Ans N → ℝ) : ℝ :=
  ∑ z, ∑ S : Finset (Fin N), (∏ i ∈ S, v i) * coef f S z * (ψ z * ψ (flip z S))

/-- For constant `v` this is the old form. -/
theorem formV_const (v : ℝ) (f : Ans N → Ans N → ℝ) (ψ : Ans N → ℝ) :
    formV (fun _ => v) f ψ = form v f ψ := by
  simp only [formV, form, Finset.prod_const]

lemma sum_tableV_coef (ρ : Matrix (Ans N) (Ans N) ℂ) (v : Fin N → ℝ)
    (c : Finset (Fin N) → Ans N → ℝ) :
    ∑ S, ∑ a, (c S a : ℂ) * tableV ρ v S a =
      ∑ y, ∑ T : Finset (Fin N),
        (((∏ i ∈ T, v i) * coef (ofTables c) T y : ℝ) : ℂ) * ρ y (flip y T) := by
  simp only [tableV_eq, coef_ofTables]
  generalize hq : (fun T : Finset (Fin N) => ∏ i ∈ T, v i) = q
  have hq' : ∀ T : Finset (Fin N), ∏ i ∈ T, v i = q T := fun T => congrFun hq T
  simp only [hq']
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  have e1 : ∀ S : Finset (Fin N), ∑ a, ∑ T : Finset (Fin N), ∑ y, (c S a : ℂ) * ((K S T a : ℂ) *
      ((q T : ℂ) * ((zi S a y : ℂ) * ρ y (flip y T)))) = ∑ y, ∑ T : Finset (Fin N), ∑ a,
        (q T : ℂ) * ((c S a : ℂ) * ((zi S a y : ℂ) * (K S T a : ℂ))) * ρ y (flip y T) := by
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
lemma re_sum_nonnegV {ρ : Matrix (Ans N) (Ans N) ℂ} (h : ρ.PosSemidef) (v : Fin N → ℝ)
    (f : Ans N → Ans N → ℝ) (hf : ∀ ψ, 0 ≤ formV v f ψ) :
    0 ≤ (∑ y, ∑ T : Finset (Fin N),
      (((∏ i ∈ T, v i) * coef f T y : ℝ) : ℂ) * ρ y (flip y T)).re := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  subst hB
  have e : (∑ y, ∑ T : Finset (Fin N),
      (((∏ i ∈ T, v i) * coef f T y : ℝ) : ℂ) * (Bᴴ * B) y (flip y T)).re =
      ∑ k, (formV v f (fun y => (B k y).re) + formV v f (fun y => (B k y).im)) := by
    simp only [formV, ← Finset.sum_add_distrib]
    rw [Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Complex.re_ofReal_mul, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [e]
  exact Finset.sum_nonneg fun k _ => add_nonneg (hf _) (hf _)

/-- **Lemma 11(a) of the paper, the direction the proof needs.** -/
theorem storiesV_of_form_nonneg (v : Fin N → ℝ)
    (h : ∀ f : Ans N → Ans N → ℝ, IsScore f → ∀ ψ, 0 ≤ formV v f ψ)
    (ρ : Matrix (Ans N) (Ans N) ℂ) (hρ : IsState ρ) : ∃ P, IsStoryV ρ v P := by
  classical
  set t : Finset (Fin N) × Ans N → ℝ := fun p => (tableV ρ v p.1 p.2).re with ht
  by_cases hm : t ∈ tablesOf '' stdSimplex ℝ (Ans N × Ans N)
  · obtain ⟨P, ⟨hP0, hP1⟩, hPt⟩ := hm
    refine ⟨fun z x => P (z, x), fun z x => hP0 _, ?_, fun S a => ?_⟩
    · rw [← hP1, Fintype.sum_prod_type]
    · rw [← tableV_real hρ.psd]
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
    have h1 := re_sum_nonnegV hρ.psd v (ofTables c) (h _ hscore)
    rw [← sum_tableV_coef] at h1
    have h2 : ∑ S, ∑ a, (c S a : ℂ) * tableV ρ v S a = ((F t - u : ℝ) : ℂ) := by
      have e : ∀ S, ∑ a, (c S a : ℂ) * tableV ρ v S a =
          ((∑ a, F (Pi.single (S, a) 1) * t (S, a) : ℝ) : ℂ) - (if S = ∅ then (u : ℂ) else 0) := by
        intro S
        have := sum_tableV hρ.trace_one v S
        simp only [hc, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, this,
          mul_one]
        congr 1
        · push_cast
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [ht, tableV_real hρ.psd]
        · split_ifs <;> simp
      simp only [e, Finset.sum_sub_distrib]
      rw [hF t]
      simp
    rw [h2, Complex.ofReal_re] at h1
    linarith

end OneStoryU
