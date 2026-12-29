import SMain

/-! Checks that the definition of `table` says what the claim says: `v` multiplies `X` averages, once
for each place, and this is what a private note of the `Z` answer at each place does. -/

open Finset Matrix
open scoped ComplexOrder

namespace OneStory

variable {N : ℕ}

/-- The sharp table of the state with private notes is the table with factor `v`. -/
theorem table_noted (ρ : Matrix (Ans N) (Ans N) ℂ) (v : ℝ) (S : Finset (Fin N)) (a : Ans N) :
    table (noted v ρ) 1 S a = table ρ v S a := by
  unfold table
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  simp only [noted, effect, Matrix.of_apply]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> cases y i <;> cases y' i <;> cases a i <;>
    simp [hS, askX_apply, askZ_apply] <;> ring

/-- `v` multiplies the average of a product of `X` answers once for each place in the product,
compared with sharp `X` (`v = 1`), whatever is asked and answered at the other places. -/
theorem average_scaled (ρ : Matrix (Ans N) (Ans N) ℂ) (v : ℝ) {S T : Finset (Fin N)} (hT : T ⊆ S)
    (b : Ans N) : average ρ v S T b = (v : ℂ) ^ T.card * average ρ 1 S T b := by
  let h : Fin N → Bool → ℂ := fun i c =>
    (if i ∈ S then 1 else if c = b i then 1 else 0) * (if i ∈ T then (sgn c : ℂ) else 1)
  have wt : ∀ a : Ans N, ∀ t : ℂ, (if (∀ i, i ∉ S → a i = b i) then
      (∏ i ∈ T, (sgn (a i) : ℂ)) * t else 0) = (∏ i, h i (a i)) * t := by
    intro a t
    simp only [h]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    split_ifs with hc
    · have one : (∏ i, if i ∈ S then (1 : ℂ) else if a i = b i then 1 else 0) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        by_cases hS : i ∈ S
        · simp [hS]
        · simp [hS, hc i hS]
      rw [one, one_mul]
    · push Not at hc
      obtain ⟨i, hS, hne⟩ := hc
      rw [Finset.prod_eq_zero (mem_univ i)]
      · simp
      · simp [hS, hne]
  have main : ∀ w : ℝ, average ρ w S T b = ∑ y, ∑ y', ρ y y' *
      ∏ i, ∑ c, h i c * (if i ∈ S then askX w c else askZ c) (y' i) (y i) := by
    intro w
    have e : average ρ w S T b = ∑ a : Ans N, (∏ i, h i (a i)) * table ρ w S a :=
      Finset.sum_congr rfl fun a _ => wt a _
    rw [e]
    simp only [table, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [effect, Matrix.of_apply, Finset.prod_mul_distrib]
    ring
  have hv : (v : ℂ) ^ T.card = ∏ i, if i ∈ T then (v : ℂ) else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [main v, main 1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [mul_left_comm, hv, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S
  · by_cases hi : i ∈ T <;> cases y i <;> cases y' i <;>
      simp [h, hS, hi, askX_apply, sgn] <;> ring
  · have hi : i ∉ T := fun q => hS (hT q)
    simp [hS, hi]

end OneStory
