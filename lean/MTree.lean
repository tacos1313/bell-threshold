import MMarg
import MGlue

/-! # Proposition 11: the pairs on a tree -/

open Finset Matrix
open scoped ComplexOrder

namespace OneStory

variable {N : ℕ}

/-! ### Marginals of the signed weights at few places are nonnegative -/

lemma sum_story_fixed (ρ : Matrix (Ans N) (Ans N) ℂ) (v : ℝ) (A : Finset (Fin N)) (b z : Ans N) :
    ∑ x, story ρ v z x * (∏ k, if k ∈ A then (if x k = b k then 1 else 0) else 1) =
      ∑ T, cf ρ v T z * K A T b := by
  simp only [story_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, ← Finset.prod_mul_distrib]
  rw [sum_prod_place (fun k c => (if k ∈ T then sgn c / 2 else 1 / 2) *
    (if k ∈ A then (if c = b k then 1 else 0) else 1)), K]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A <;> by_cases hT : k ∈ T <;> cases b k <;> simp [hA, hT, sgn] <;> norm_num

lemma abs_K {A T : Finset (Fin N)} (h : T ⊆ A) (b : Ans N) : |K A T b| = (1 / 2) ^ A.card := by
  have : (1 / 2 : ℝ) ^ A.card = ∏ k, if k ∈ A then (1 / 2 : ℝ) else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [this, K, Finset.abs_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A
  · by_cases hT : k ∈ T
    · simp [hA, hT, abs_div, abs_sgn]
    · simp [hA, hT]
  · have hT : k ∉ T := fun hT => hA (h hT)
    simp [hA, hT]

/-- If `(1+v)^|A| ≤ 2`, the weights with the second answers fixed on `A` add up to at least `0`,
for each `z`. In the paper: the bracket is at least `1 - 2v - v²`. -/
lemma fixed_nonneg {ρ : Matrix (Ans N) (Ans N) ℂ} (h : ρ.PosSemidef) {v : ℝ} (hv : 0 ≤ v)
    {A : Finset (Fin N)} (hA : (1 + v) ^ A.card ≤ 2) (b z : Ans N) :
    0 ≤ ∑ x, story ρ v z x * (∏ k, if k ∈ A then (if x k = b k then 1 else 0) else 1) := by
  rw [sum_story_fixed]
  have e1 : ∑ T, cf ρ v T z * K A T b = ∑ T ∈ A.powerset, cf ρ v T z * K A T b := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun T _ hT => ?_).symm
    rw [K_eq_zero (fun h => hT (Finset.mem_powerset.2 h)), mul_zero]
  have hK : K A ∅ b = (1 / 2) ^ A.card := by
    rw [← abs_K (Finset.empty_subset A) b, abs_of_nonneg]
    refine Finset.prod_nonneg fun k _ => ?_
    by_cases hk : k ∈ A <;> simp [hk]
  rw [e1, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset A), cf_empty, hK]
  have hz := pz_nonneg h z
  have h1 : |∑ T ∈ A.powerset.erase ∅, cf ρ v T z * K A T b| ≤
      ∑ T ∈ A.powerset.erase ∅, pz ρ z * (1 / 2) ^ A.card * v ^ T.card := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT => ?_)
    rw [abs_mul, abs_K (Finset.mem_powerset.1 (Finset.mem_of_mem_erase hT)), cf, abs_mul,
      abs_of_nonneg hz]
    have := mul_le_mul_of_nonneg_left (mean_abs_le h hv T z) hz
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ A.card := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this h2]
  have h2 : ∑ T ∈ A.powerset, v ^ T.card = (1 + v) ^ A.card := by
    have := Finset.sum_pow_mul_eq_add_pow v 1 A
    simpa [add_comm] using this
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset A)] at h2
  simp only [Finset.card_empty, pow_zero] at h2
  rw [← Finset.mul_sum] at h1
  have h3 := (abs_le.1 h1).1
  have h4 : 0 ≤ pz ρ z * (1 / 2) ^ A.card := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (show ∑ T ∈ A.powerset.erase ∅, v ^ T.card ≤ 1 by linarith) h4]

/-! ### Both answers at each place together -/

/-- A weight on all `2N` answers as a weight on assignments of a pair of answers to each place. -/
def paired (P : Ans N → Ans N → ℝ) (f : Fin N → Bool × Bool) : ℝ :=
  P (fun k => (f k).1) (fun k => (f k).2)

/-- The way back. -/
def unpaired (P : (Fin N → Bool × Bool) → ℝ) (z x : Ans N) : ℝ := P fun k => (z k, x k)

lemma sum_pairs (F : (Fin N → Bool × Bool) → ℝ) :
    ∑ f, F f = ∑ z : Ans N, ∑ x : Ans N, F fun k => (z k, x k) := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => Bool) (fun _ => Bool)).symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

lemma one_eq (P : (Fin N → Bool × Bool) → ℝ) (i : Fin N) (s : Bool × Bool) :
    Glue.one P i s = ∑ z, ∑ x, unpaired P z x * if (z i, x i) = s then 1 else 0 := sum_pairs _

lemma marg_eq_two (P : (Fin N → Bool × Bool) → ℝ) (i j : Fin N) (w u : Ans 2) :
    marg ![i, j] (unpaired P) w u = Glue.two P i j (w 0, u 0) (w 1, u 1) := by
  rw [Glue.two, sum_pairs, marg]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  have e : ((fun k => z (![i, j] k)) = w ∧ (fun k => x (![i, j] k)) = u) ↔
      ((z i, x i) = (w 0, u 0) ∧ (z j, x j) = (w 1, u 1)) := by
    simp only [funext_iff, Fin.forall_fin_two, Prod.mk.injEq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  simp only [e, unpaired]
  by_cases h1 : (z i, x i) = (w 0, u 0) <;> by_cases h2 : (z j, x j) = (w 1, u 1) <;> simp [h1, h2]

lemma one_nonneg' {ρ : Matrix (Ans N) (Ans N) ℂ} (h : ρ.PosSemidef) {v : ℝ} (hv : 0 ≤ v)
    (hv2 : (1 + v) ^ 2 ≤ 2) (i : Fin N) (s : Bool × Bool) :
    0 ≤ Glue.one (paired (story ρ v)) i s := by
  rw [one_eq]
  refine Finset.sum_nonneg fun z _ => ?_
  have h1 : (1 + v) ^ ({i} : Finset (Fin N)).card ≤ 2 := by
    rw [Finset.card_singleton, pow_one]; nlinarith
  have := fixed_nonneg h hv h1 (fun _ => s.2) z
  have e : ∀ x : Ans N, (∏ k, if k ∈ ({i} : Finset (Fin N)) then (if x k = s.2 then (1 : ℝ) else 0)
      else 1) = if x i = s.2 then 1 else 0 := by
    intro x
    simp only [Finset.mem_singleton]
    rw [Finset.prod_ite_eq' univ i, ite_eq_left (mem_univ i)]
  simp only [e] at this
  have e2 : ∀ x : Ans N, unpaired (paired (story ρ v)) z x * (if (z i, x i) = s then 1 else 0) =
      (if z i = s.1 then 1 else 0) * (story ρ v z x * if x i = s.2 then 1 else 0) := by
    intro x
    simp only [unpaired, paired, Prod.ext_iff]
    by_cases h1 : z i = s.1 <;> by_cases h2 : x i = s.2 <;> simp [h1, h2]
  simp only [e2, ← Finset.mul_sum]
  exact mul_nonneg (by split_ifs <;> norm_num) this

lemma two_nonneg' {ρ : Matrix (Ans N) (Ans N) ℂ} (h : ρ.PosSemidef) {v : ℝ} (hv : 0 ≤ v)
    (hv2 : (1 + v) ^ 2 ≤ 2) {i j : Fin N} (hij : i ≠ j) (s t : Bool × Bool) :
    0 ≤ Glue.two (paired (story ρ v)) i j s t := by
  rw [Glue.two, sum_pairs]
  refine Finset.sum_nonneg fun z _ => ?_
  have h1 : (1 + v) ^ ({i, j} : Finset (Fin N)).card ≤ 2 := by
    rw [Finset.card_pair hij]; exact hv2
  have := fixed_nonneg h hv h1 (fun k => if k = i then s.2 else t.2) z
  have e : ∀ x : Ans N, (∏ k, if k ∈ ({i, j} : Finset (Fin N)) then
      (if x k = (if k = i then s.2 else t.2) then (1 : ℝ) else 0) else 1) =
      (if x i = s.2 then 1 else 0) * if x j = t.2 then 1 else 0 := by
    intro x
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pair hij]
    simp [hij.symm]
  simp only [e] at this
  have e2 : ∀ x : Ans N, paired (story ρ v) (fun k => (z k, x k)) *
      ((if (z i, x i) = s then 1 else 0) * (if (z j, x j) = t then 1 else 0)) =
      ((if z i = s.1 then 1 else 0) * (if z j = t.1 then 1 else 0)) *
        (story ρ v z x * ((if x i = s.2 then 1 else 0) * if x j = t.2 then 1 else 0)) := by
    intro x
    simp only [paired, Prod.ext_iff]
    by_cases h1 : z i = s.1 <;> by_cases h2 : x i = s.2 <;> by_cases h3 : z j = t.1 <;>
      by_cases h4 : x j = t.2 <;> simp [h1, h2, h3, h4]
  simp only [e2, ← Finset.mul_sum]
  exact mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) this

/-! ### Proposition 11 -/

lemma story_tablesG {ρ : Matrix (Ans N) (Ans N) ℂ} (h : ρ.PosSemidef) (v : ℝ) :
    Tables ((v : ℂ) • pauliX) ρ (story ρ v) := by
  intro S a
  rw [story_tables h]
  simp only [tableG, table, effectG, effect, askG_X]

/-- Proposition 11 for a forest. -/
theorem forest_story (G : SimpleGraph (Fin N)) (hG : G.IsAcyclic) {v : ℝ} (h0 : 0 ≤ v)
    (h1 : v ≤ √2 - 1) {ρ : Matrix (Ans N) (Ans N) ℂ} (hρ : IsState ρ) :
    ∃ P : Ans N → Ans N → ℝ, (∀ z x, 0 ≤ P z x) ∧ ∑ z, ∑ x, P z x = 1 ∧
      ∀ i j, G.Adj i j → IsStory (reduced ![i, j] ρ) v (marg ![i, j] P) := by
  have hv2 : (1 + v) ^ 2 ≤ 2 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have := pow_le_pow_left₀ (by linarith) (show 1 + v ≤ √2 by linarith) 2
    linarith
  have ht : ∑ f, paired (story ρ v) f = 1 := by
    rw [sum_pairs]
    have := congrArg Complex.re hρ.trace_one
    have e := story_total ρ v
    simp only [paired]
    rw [e]
    simpa [Matrix.trace, pz] using this
  obtain ⟨P, p0, p1, -, p3⟩ := Glue.glue (paired (story ρ v)) ht (one_nonneg' hρ.psd h0 hv2) G hG
    fun i j hij => two_nonneg' hρ.psd h0 hv2 hij.ne
  refine ⟨unpaired P, fun z x => p0 _, by rw [← p1, sum_pairs]; rfl, fun i j hij => ?_⟩
  have inj : Function.Injective ![i, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [hij.ne, hij.ne']
  have e : marg ![i, j] (unpaired P) = marg ![i, j] (story ρ v) := by
    funext w u
    rw [marg_eq_two, p3 i j hij, ← marg_eq_two]
    rfl
  rw [isStory_iff]
  refine ⟨marg_nonneg _ fun z x => p0 _, ?_, ?_⟩
  · rw [marg_total, ← p1, sum_pairs]; rfl
  · rw [e]
    exact ((story_tablesG hρ.psd v).means.marg inj).tables

/-- **Proposition 11.** For `0 ≤ v ≤ √2 - 1`, every tree on `N` places and every joint state, one
distribution of all `2N` answers has, at every edge, the behaviour of the two-place reduced state. -/
theorem tree_story (G : SimpleGraph (Fin N)) (hG : G.IsTree) {v : ℝ} (h0 : 0 ≤ v)
    (h1 : v ≤ √2 - 1) {ρ : Matrix (Ans N) (Ans N) ℂ} (hρ : IsState ρ) :
    ∃ P : Ans N → Ans N → ℝ, (∀ z x, 0 ≤ P z x) ∧ ∑ z, ∑ x, P z x = 1 ∧
      ∀ i j, G.Adj i j → IsStory (reduced ![i, j] ρ) v (marg ![i, j] P) :=
  forest_story G hG.isAcyclic h0 h1 hρ

end OneStory
