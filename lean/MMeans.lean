import MDefs

/-! # Tables and means of products

`P` gives back every table exactly when, for every product in which each place contributes
`α + β z + γ x`, its mean is the quantum mean of `⊗ (α + β Z + γ B)`. -/

open Finset Matrix
open scoped ComplexOrder

namespace OneStory

variable {N : ℕ}

/-- `P` gives back every table (positivity and total not required). -/
def Tables (B : Matrix Bool Bool ℂ) (ρ : Matrix (Ans N) (Ans N) ℂ) (P : Ans N → Ans N → ℝ) : Prop :=
  ∀ (S : Finset (Fin N)) (a : Ans N),
    ((∑ z, ∑ x, if seen S z x = a then P z x else 0 : ℝ) : ℂ) = tableG B ρ S a

/-- The mean of `∏ (α_i + β_i z_i + γ_i x_i)`. -/
def meanP (P : Ans N → Ans N → ℝ) (α β γ : Fin N → ℝ) : ℝ :=
  ∑ z, ∑ x, P z x * ∏ i, (α i + β i * sgn (z i) + γ i * sgn (x i))

/-- The one-place observable `α + β Z + γ B`. -/
noncomputable def lin (B : Matrix Bool Bool ℂ) (α β γ : ℝ) : Matrix Bool Bool ℂ :=
  (α : ℂ) • 1 + (β : ℂ) • pauliZ + (γ : ℂ) • B

/-- All means of products are the quantum ones. -/
def Means (B : Matrix Bool Bool ℂ) (ρ : Matrix (Ans N) (Ans N) ℂ) (P : Ans N → Ans N → ℝ) : Prop :=
  ∀ α β γ : Fin N → ℝ, (meanP P α β γ : ℂ) = (ρ * prodOp fun i => lin B (α i) (β i) (γ i)).trace

lemma prod_add_ite {R : Type*} [CommRing R] (f g : Fin N → R) :
    ∏ i, (f i + g i) = ∑ S : Finset (Fin N), ∏ i, if i ∈ S then f i else g i := by
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_ite]
  congr 1
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i; simp
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i; simp

lemma effectG_eq (B : Matrix Bool Bool ℂ) (S : Finset (Fin N)) (a : Ans N) :
    effectG B S a = prodOp fun i => if i ∈ S then askG B (a i) else askZ (a i) := rfl

lemma askG_eq_lin (B : Matrix Bool Bool ℂ) (b : Bool) : askG B b = lin B (1 / 2) 0 (sgn b / 2) := by
  ext c d
  simp [askG, lin]
  ring

lemma askZ_eq_lin (B : Matrix Bool Bool ℂ) (b : Bool) : askZ b = lin B (1 / 2) (sgn b / 2) 0 := by
  ext c d
  simp [askZ, lin]
  ring

lemma sgn_half (b c : Bool) : 1 / 2 + sgn b / 2 * sgn c = if c = b then 1 else 0 := by
  cases b <;> cases c <;> norm_num [sgn]

theorem Means.tables {B : Matrix Bool Bool ℂ} {ρ : Matrix (Ans N) (Ans N) ℂ}
    {P : Ans N → Ans N → ℝ} (h : Means B ρ P) : Tables B ρ P := by
  intro S a
  have := h (fun _ => 1 / 2) (fun i => if i ∈ S then 0 else sgn (a i) / 2)
    (fun i => if i ∈ S then sgn (a i) / 2 else 0)
  have e1 : (fun i => lin B (1 / 2) (if i ∈ S then 0 else sgn (a i) / 2)
      (if i ∈ S then sgn (a i) / 2 else 0)) =
      fun i => if i ∈ S then askG B (a i) else askZ (a i) := by
    funext i
    by_cases hi : i ∈ S
    · simp only [hi, ite_true, askG_eq_lin]
    · simp only [hi, ite_false, askZ_eq_lin B]
  rw [e1] at this
  rw [tableG, effectG_eq, ← this, meanP]
  congr 1
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  have e2 : ∀ i, (1 / 2 + (if i ∈ S then 0 else sgn (a i) / 2) * sgn (z i) +
      (if i ∈ S then sgn (a i) / 2 else 0) * sgn (x i)) = if seen S z x i = a i then 1 else 0 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ite_true, zero_mul, add_zero, seen, sgn_half]
    · simp only [hi, ite_false, zero_mul, add_zero, seen, sgn_half]
  simp only [e2]
  by_cases hs : seen S z x = a
  · simp [hs]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
    rw [ite_eq_right hs, Finset.prod_eq_zero (mem_univ i) (by simp [hi]), mul_zero]

lemma sum_sgn_askG (B : Matrix Bool Bool ℂ) (γ : ℝ) :
    (((γ * sgn true : ℝ) : ℂ) • askG B true + ((γ * sgn false : ℝ) : ℂ) • askG B false) =
      (γ : ℂ) • B := by
  ext c d
  simp [askG, sgn]
  ring

lemma sum_sgn_askZ (α β : ℝ) :
    (((α + β * sgn true : ℝ) : ℂ) • askZ true + ((α + β * sgn false : ℝ) : ℂ) • askZ false) =
      (α : ℂ) • 1 + (β : ℂ) • pauliZ := by
  ext c d
  simp [askZ, sgn]
  ring

theorem Tables.means {B : Matrix Bool Bool ℂ} {ρ : Matrix (Ans N) (Ans N) ℂ}
    {P : Ans N → Ans N → ℝ} (h : Tables B ρ P) : Means B ρ P := by
  intro α β γ
  let G : Finset (Fin N) → Ans N → ℝ := fun S a =>
    ∏ i, if i ∈ S then γ i * sgn (a i) else α i + β i * sgn (a i)
  have e1 : meanP P α β γ =
      ∑ S, ∑ a, G S a * ∑ z, ∑ x, if seen S z x = a then P z x else 0 := by
    have : ∀ z x, P z x * ∏ i, (α i + β i * sgn (z i) + γ i * sgn (x i)) =
        ∑ S, ∑ a, G S a * if seen S z x = a then P z x else 0 := by
      intro z x
      have : ∏ i, (α i + β i * sgn (z i) + γ i * sgn (x i)) = ∑ S, G S (seen S z x) := by
        simp only [add_comm (α _ + β _ * _)]
        rw [prod_add_ite]
        refine Finset.sum_congr rfl fun S _ => Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ S <;> simp [hi, seen]
      rw [this, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, ite_true]
      ring
    simp only [meanP, this, Finset.mul_sum]
    calc _ = ∑ z, ∑ S, ∑ x, ∑ a, G S a * (if seen S z x = a then P z x else 0) :=
          Finset.sum_congr rfl fun z _ => Finset.sum_comm
      _ = ∑ S, ∑ z, ∑ x, ∑ a, G S a * (if seen S z x = a then P z x else 0) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun S _ => ?_
          calc _ = ∑ z, ∑ a, ∑ x, G S a * (if seen S z x = a then P z x else 0) :=
                Finset.sum_congr rfl fun z _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
  have e2 : (prodOp fun i => lin B (α i) (β i) (γ i)) =
      ∑ S : Finset (Fin N), ∑ a, (G S a : ℂ) • effectG B S a := by
    ext y y'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, effectG, Matrix.of_apply, prodOp]
    have : ∀ i, lin B (α i) (β i) (γ i) (y i) (y' i) =
        ((γ i : ℂ) • B) (y i) (y' i) + ((α i : ℂ) • 1 + (β i : ℂ) • pauliZ) (y i) (y' i) := by
      intro i; simp [lin]; ring
    simp only [this]
    rw [prod_add_ite]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [G, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    rw [sum_prod_place (fun i b => ((if i ∈ S then γ i * sgn b else α i + β i * sgn b : ℝ) : ℂ) *
      (if i ∈ S then askG B b else askZ b) (y i) (y' i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [hi, ite_true]
      rw [← sum_sgn_askG B (γ i)]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    · simp only [hi, ite_false]
      rw [← sum_sgn_askZ (α i) (β i)]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e1, e2, Matrix.mul_sum, Matrix.trace_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.ofReal_mul, h S a, Matrix.mul_smul, Matrix.trace_smul, tableG, smul_eq_mul]

lemma prodOp_one : (prodOp fun _ : Fin N => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext y y'
  simp only [prodOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = y'
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [ite_eq_right h, Finset.prod_eq_zero (mem_univ i) (by simp [hi])]

/-- With the right means, the total is the trace. -/
lemma Means.total {B : Matrix Bool Bool ℂ} {ρ : Matrix (Ans N) (Ans N) ℂ}
    {P : Ans N → Ans N → ℝ} (h : Means B ρ P) (hρ : ρ.trace = 1) : ∑ z, ∑ x, P z x = 1 := by
  have := h (fun _ => 1) (fun _ => 0) (fun _ => 0)
  have e : (fun _ : Fin N => lin B 1 0 0) = fun _ => 1 := by funext i; simp [lin]
  rw [e, prodOp_one, mul_one, hρ] at this
  have h2 : meanP P (fun _ => 1) (fun _ => 0) (fun _ => 0) = 1 := by exact_mod_cast this
  simpa [meanP] using h2

theorem isStoryG_of_means {B : Matrix Bool Bool ℂ} {ρ : Matrix (Ans N) (Ans N) ℂ}
    {P : Ans N → Ans N → ℝ} (hρ : ρ.trace = 1) (h0 : ∀ z x, 0 ≤ P z x) (h : Means B ρ P) :
    IsStoryG B ρ P := ⟨h0, h.total hρ, h.tables⟩

theorem IsStoryG.means {B : Matrix Bool Bool ℂ} {ρ : Matrix (Ans N) (Ans N) ℂ}
    {P : Ans N → Ans N → ℝ} (h : IsStoryG B ρ P) : Means B ρ P := Tables.means h.tables

/-! ### Random post-processing of the second answer -/

/-- The chance that the new answer is `b`, given the two old ones: its mean is `l x + m z`. -/
noncomputable def redo (l m : ℝ) (z x b : Bool) : ℝ := (1 + sgn b * (l * sgn x + m * sgn z)) / 2

/-- Replace each `x_i` by a random function of `(z_i, x_i)`. -/
noncomputable def redone (l m : ℝ) (P : Ans N → Ans N → ℝ) (z x' : Ans N) : ℝ :=
  ∑ x, P z x * ∏ i, redo l m (z i) (x i) (x' i)

lemma redo_nonneg {l m : ℝ} (h : |l| + |m| ≤ 1) (z x b : Bool) : 0 ≤ redo l m z x b := by
  have h1 := abs_le.1 (le_refl |l|)
  have h2 := abs_le.1 (le_refl |m|)
  unfold redo
  cases z <;> cases x <;> cases b <;> simp only [sgn] <;> norm_num <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma mean_redone (l m : ℝ) (P : Ans N → Ans N → ℝ) (α β γ : Fin N → ℝ) :
    meanP (redone l m P) α β γ = meanP P α (fun i => β i + γ i * m) (fun i => γ i * l) := by
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [redone, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, ← Finset.prod_mul_distrib]
  congr 1
  rw [sum_prod_place (fun i b => redo l m (z i) (x i) b * (α i + β i * sgn (z i) + γ i * sgn b))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have st : sgn true = -1 := by simp [sgn]
  have sf : sgn false = 1 := by simp [sgn]
  simp only [redo, st, sf]
  ring

/-- **Post-processing.** A story for `Z, B` gives one for `Z, l B + m Z` whenever `|l| + |m| ≤ 1`. -/
theorem IsStoryG.redone {B : Matrix Bool Bool ℂ} {ρ : Matrix (Ans N) (Ans N) ℂ}
    {P : Ans N → Ans N → ℝ} (hρ : ρ.trace = 1) (h : IsStoryG B ρ P) {l m : ℝ} (hlm : |l| + |m| ≤ 1) :
    IsStoryG ((l : ℂ) • B + (m : ℂ) • pauliZ) ρ (redone l m P) := by
  refine isStoryG_of_means hρ (fun z x' => Finset.sum_nonneg fun x _ =>
    mul_nonneg (h.nonneg z x) (Finset.prod_nonneg fun i _ => redo_nonneg hlm _ _ _)) ?_
  intro α β γ
  rw [mean_redone, h.means]
  congr 2
  congr 1
  funext i
  ext c d
  simp [lin]
  ring

theorem AllLocalG.redone {B : Matrix Bool Bool ℂ} (h : AllLocalG N B) {l m : ℝ}
    (hlm : |l| + |m| ≤ 1) : AllLocalG N ((l : ℂ) • B + (m : ℂ) • pauliZ) := fun ρ hρ => by
  obtain ⟨P, hP⟩ := h ρ hρ
  exact ⟨_, hP.redone hρ.trace_one hlm⟩

end OneStory
