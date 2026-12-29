import Mathlib

/-! # C6, first half: a partition of unity on the line -/

open Finset

namespace OneStory

/-- A cosine bump on `[-1, 1]`. -/
noncomputable def bump (t : ℝ) : ℝ := Real.cos (Real.pi / 2 * min |t| 1)

lemma bump_zero {t : ℝ} (h : 1 ≤ |t|) : bump t = 0 := by
  rw [bump, min_eq_right h, mul_one, Real.cos_pi_div_two]

lemma abs_lt_of_bump {t : ℝ} (h : bump t ≠ 0) : |t| < 1 := by
  by_contra h1
  exact h (bump_zero (not_lt.1 h1))

lemma abs_cos_sub_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.cos) (C := 1) (s := Set.univ)
    (x := y) (y := x) (fun x _ => Real.differentiableAt_cos)
    (fun x _ => by rw [Real.deriv_cos, norm_neg]; exact Real.abs_sin_le_one x) convex_univ
    (Set.mem_univ _) (Set.mem_univ _)
  simpa using h

lemma bump_lip (s t : ℝ) : |bump s - bump t| ≤ Real.pi / 2 * |s - t| := by
  unfold bump
  refine (abs_cos_sub_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |min |s| 1 - min |t| 1| ≤ max |(|s| - |t|)| |(1 : ℝ) - 1| := abs_min_sub_min_le_max _ _ _ _
    _ = |(|s| - |t|)| := by simp
    _ ≤ _ := abs_abs_sub_abs_le _ _

/-- The bumps that can be nonzero at `u`. -/
lemma bump_support {u : ℝ} {b : ℤ} (h : bump (u - b) ≠ 0) : b = ⌊u⌋ ∨ b = ⌊u⌋ + 1 := by
  have h1 := abs_lt.1 (abs_lt_of_bump h)
  have h2 := Int.floor_le u
  have h3 := Int.lt_floor_add_one u
  have h4 : ((⌊u⌋ : ℤ) : ℝ) < b + 1 := by linarith
  have h5 : (b : ℝ) < ⌊u⌋ + 1 + 1 := by linarith
  have h4' : ⌊u⌋ < b + 1 := by exact_mod_cast h4
  have h5' : b < ⌊u⌋ + 1 + 1 := by exact_mod_cast h5
  omega

lemma bump_sq_sum {u : ℝ} (B : Finset ℤ) (h1 : ⌊u⌋ ∈ B) (h2 : ⌊u⌋ + 1 ∈ B) :
    ∑ b ∈ B, bump (u - b) ^ 2 = 1 := by
  rw [← Finset.sum_subset (s₁ := {⌊u⌋, ⌊u⌋ + 1})]
  · rw [Finset.sum_pair (by omega)]
    have g1 := Int.floor_le u
    have g2 := Int.lt_floor_add_one u
    push_cast
    unfold bump
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), min_eq_left (by linarith),
      min_eq_left (by linarith)]
    have : Real.pi / 2 * -(u - (⌊u⌋ + 1)) = Real.pi / 2 - Real.pi / 2 * (u - ⌊u⌋) := by ring
    rw [this, Real.cos_pi_div_two_sub, Real.cos_sq_add_sin_sq]
  · intro b hb
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl <;> assumption
  · intro b _ hb
    by_contra h
    have : bump (u - b) ≠ 0 := fun h0 => h (by rw [h0]; norm_num)
    simp only [mem_insert, mem_singleton] at hb
    exact hb (bump_support this)

lemma bump_diff_sum (B : Finset ℤ) (u u' : ℝ) :
    ∑ b ∈ B, (bump (u - b) - bump (u' - b)) ^ 2 ≤ Real.pi ^ 2 * (u - u') ^ 2 := by
  have h1 : ∀ b : ℤ, (bump (u - b) - bump (u' - b)) ^ 2 ≤ (Real.pi / 2) ^ 2 * (u - u') ^ 2 := by
    intro b
    have := bump_lip (u - b) (u' - b)
    rw [sub_sub_sub_cancel_right] at this
    rw [← mul_pow]
    apply sq_le_sq.2
    rwa [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)]
  set S : Finset ℤ := {⌊u⌋, ⌊u⌋ + 1, ⌊u'⌋, ⌊u'⌋ + 1} with hS
  have hc : (S.card : ℝ) ≤ 4 := by exact_mod_cast Finset.card_le_four
  calc ∑ b ∈ B, (bump (u - b) - bump (u' - b)) ^ 2
      ≤ ∑ b ∈ B ∩ S, (bump (u - b) - bump (u' - b)) ^ 2 := by
        rw [← Finset.sum_subset (Finset.inter_subset_left : B ∩ S ⊆ B)]
        intro b hb hb'
        have hbS : b ∉ S := fun h => hb' (Finset.mem_inter.2 ⟨hb, h⟩)
        simp only [hS, mem_insert, mem_singleton, not_or] at hbS
        have e1 : bump (u - b) = 0 := by
          by_contra h; rcases bump_support h with h | h
          · exact hbS.1 h
          · exact hbS.2.1 h
        have e2 : bump (u' - b) = 0 := by
          by_contra h; rcases bump_support h with h | h
          · exact hbS.2.2.1 h
          · exact hbS.2.2.2 h
        rw [e1, e2]; norm_num
    _ ≤ ∑ b ∈ S, (bump (u - b) - bump (u' - b)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => sq_nonneg _
    _ ≤ ∑ _b ∈ S, (Real.pi / 2) ^ 2 * (u - u') ^ 2 := Finset.sum_le_sum fun b _ => h1 b
    _ = S.card * ((Real.pi / 2) ^ 2 * (u - u') ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * ((Real.pi / 2) ^ 2 * (u - u') ^ 2) := by gcongr
    _ = _ := by ring

/-- The weight of a score falls off faster than the bumps vary. -/
lemma min_exp_sq (p q c : ℝ) (h1 : c ≤ Real.exp p) (h2 : c ≤ Real.exp q) :
    c * (p - q) ^ 2 ≤ 8 * (Real.exp (p / 2) * Real.exp (q / 2)) := by
  have key : ∀ p q : ℝ, p ≤ q → c ≤ Real.exp p →
      c * (p - q) ^ 2 ≤ 8 * (Real.exp (p / 2) * Real.exp (q / 2)) := by
    intro p q hpq hc
    have h3 := Real.quadratic_le_exp_of_nonneg (x := (q - p) / 2) (by linarith)
    have h4 : (p - q) ^ 2 ≤ 8 * Real.exp ((q - p) / 2) := by nlinarith
    calc c * (p - q) ^ 2 ≤ Real.exp p * (p - q) ^ 2 := by gcongr
      _ ≤ Real.exp p * (8 * Real.exp ((q - p) / 2)) := by gcongr
      _ = 8 * (Real.exp p * Real.exp ((q - p) / 2)) := by ring
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  rcases le_total p q with h | h
  · exact key p q h h1
  · have := key q p h h2
    rw [mul_comm (Real.exp (p / 2))]
    calc c * (p - q) ^ 2 = c * (q - p) ^ 2 := by ring
      _ ≤ _ := this

end OneStory
