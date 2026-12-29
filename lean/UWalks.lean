import LWalks

/-! # Weighted counting of walks

Walks and patterns are those of `onestory-large/LWalks.lean`. There every list of places had weight
`N^(-length)`; here place `i` has its own weight `p i`, with `∑ p i ≤ 1`. -/

open Finset

namespace OneStoryU

open OneStory

variable {N : ℕ}

/-- The weight of a list of places: the product of the weights of its entries. -/
def wt (p : Fin N → ℝ) (l : List (Fin N)) : ℝ := (l.map p).prod

@[simp] lemma wt_nil (p : Fin N → ℝ) : wt p [] = 1 := rfl
@[simp] lemma wt_cons (p : Fin N → ℝ) (i : Fin N) (l : List (Fin N)) :
    wt p (i :: l) = p i * wt p l := by simp [wt]
@[simp] lemma wt_append (p : Fin N → ℝ) (l l' : List (Fin N)) :
    wt p (l ++ l') = wt p l * wt p l' := by simp [wt]
@[simp] lemma wt_reverse (p : Fin N → ℝ) (l : List (Fin N)) : wt p l.reverse = wt p l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.reverse_cons, wt_append, ih, wt_cons, wt_cons, wt_nil]; ring

lemma wt_nonneg {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i) (l : List (Fin N)) : 0 ≤ wt p l := by
  induction l with
  | nil => simp
  | cons i l ih => rw [wt_cons]; exact mul_nonneg (hp i) ih

lemma wt_nodup (p : Fin N → ℝ) {l : List (Fin N)} (h : l.Nodup) :
    wt p l = ∏ i ∈ l.toFinset, p i := (List.prod_toFinset p h).symm

lemma wt_scale {τ : ℝ} (hτ : τ ≠ 0) (v : Fin N → ℝ) (l : List (Fin N)) :
    wt v l = τ ^ l.length * wt (fun i => v i / τ) l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have e : v i = τ * (v i / τ) := by field_simp
    rw [wt_cons, wt_cons, ih, List.length_cons, pow_succ]
    linear_combination (τ ^ l.length * wt (fun i => v i / τ) l) * e

/-- For constant weights this is the old count. -/
lemma wt_const (c : ℝ) (l : List (Fin N)) : wt (fun _ => c) l = c ^ l.length := by simp [wt]

lemma sum_tails_wt (p : Fin N → ℝ) (s : Finset (List (Fin N))) (hs : [] ∉ s) :
    ∑ l ∈ s, wt p l = ∑ i, p i * ∑ l ∈ tails s i, wt p l := by
  rw [sum_tails s hs]
  simp only [wt_cons, ← Finset.mul_sum]

lemma avgV_le {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (g : Fin N → ℝ) (h : ∀ i, g i ≤ c) : ∑ i, p i * g i ≤ c := by
  calc ∑ i, p i * g i ≤ ∑ i, p i * c :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)
    _ = (∑ i, p i) * c := by rw [Finset.sum_mul]
    _ ≤ c := mul_le_of_le_one_left hc hp1

lemma sum_wt_le_one_of_nil {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i) {s : Finset (List (Fin N))}
    (h : s ⊆ {[]}) : ∑ l ∈ s, wt p l ≤ 1 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg h fun l _ _ => wt_nonneg hp l).trans ?_
  simp

/-- **Kraft's inequality for weighted walks.** From a fixed start, the walks that end in `G` at their
`J`-th visit have total weight at most `1`, whatever their lengths. -/
lemma kraftV (G : Ans N → Prop) [DecidablePred G] {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i ≤ 1) (M : ℕ) : ∀ (c J : ℕ) (z : Ans N) (s : Finset (List (Fin N))),
    (∀ l ∈ s, (l = [] ∨ G (endp z l)) ∧ (pat G c z l).length = J ∧ l.length ≤ M) →
      ∑ l ∈ s, wt p l ≤ 1 := by
  induction M with
  | zero =>
    intro c J z s h
    exact sum_wt_le_one_of_nil hp fun l hl => by
      have := (h l hl).2.2
      simpa using this
  | succ M ih =>
    intro c J z s h
    by_cases hJ : J = 0
    · refine sum_wt_le_one_of_nil hp fun l hl => ?_
      rw [Finset.mem_singleton]
      by_contra hne
      have h1 := h l hl
      have h2 := pat_ne_nil G l c z hne (h1.1.resolve_left hne)
      rw [hJ, List.length_eq_zero_iff] at h1
      exact h2 h1.2.1
    · have hn : [] ∉ s := fun hn => hJ (by simpa using (h _ hn).2.1.symm)
      rw [sum_tails_wt p s hn]
      refine avgV_le hp hp1 zero_le_one _ fun i => ?_
      by_cases hs : G (step z i)
      · refine ih 0 (J - 1) (step z i) _ fun l hl => ?_
        have h1 := h _ (mem_tails.1 hl)
        rw [pat_cons, if_pos hs] at h1
        simp only [List.length_cons] at h1
        exact ⟨Or.inr (h1.1.resolve_left (by simp)), by omega, by omega⟩
      · refine ih (c + 1) J (step z i) _ fun l hl => ?_
        have h1 := h _ (mem_tails.1 hl)
        rw [pat_cons, if_neg hs] at h1
        simp only [List.length_cons] at h1
        exact ⟨Or.inr (h1.1.resolve_left (by simp)), h1.2.1, by omega⟩

/-- Lists of a fixed length have total weight at most `1`. -/
lemma countV_le {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) (k : ℕ)
    (s : Finset (List (Fin N))) (h : ∀ l ∈ s, l.length = k) : ∑ l ∈ s, wt p l ≤ 1 := by
  induction k generalizing s with
  | zero =>
    exact sum_wt_le_one_of_nil hp fun l hl => by
      have := h l hl
      simpa using this
  | succ k ih =>
    have hn : [] ∉ s := fun hn => by simpa using h _ hn
    rw [sum_tails_wt p s hn]
    refine avgV_le hp hp1 zero_le_one _ fun i => ih _ fun l hl => ?_
    simpa using h _ (mem_tails.1 hl)

/-- Lists of length `k` that meet a set `T` have total weight at most `k * p(T)`. -/
lemma meetV_le {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) (T : Finset (Fin N))
    (k : ℕ) (s : Finset (List (Fin N))) (h : ∀ l ∈ s, l.length = k ∧ ∃ i ∈ l, i ∈ T) :
    ∑ l ∈ s, wt p l ≤ k * ∑ i ∈ T, p i := by
  have hT : 0 ≤ ∑ i ∈ T, p i := Finset.sum_nonneg fun i _ => hp i
  induction k generalizing s with
  | zero =>
    rw [Finset.sum_eq_zero]
    · simp
    · intro l hl
      obtain ⟨h1, i, h2, -⟩ := h l hl
      rw [List.length_eq_zero_iff] at h1
      subst h1; simp at h2
  | succ k ih =>
    have hn : [] ∉ s := fun hn => by simpa using (h _ hn).1
    rw [sum_tails_wt p s hn]
    have hk : 0 ≤ (k : ℝ) * ∑ i ∈ T, p i := by positivity
    have h1 : ∀ i, ∑ l ∈ tails s i, wt p l ≤
        k * (∑ i ∈ T, p i) + if i ∈ T then 1 else 0 := by
      intro i
      split_ifs with hi
      · have := countV_le hp hp1 k (tails s i) fun l hl => by simpa using (h _ (mem_tails.1 hl)).1
        linarith
      · rw [add_zero]
        refine ih _ fun l hl => ?_
        obtain ⟨g1, j, g2, g3⟩ := h _ (mem_tails.1 hl)
        refine ⟨by simpa using g1, j, ?_, g3⟩
        rcases List.mem_cons.1 g2 with rfl | g2
        · exact absurd g3 hi
        · exact g2
    calc ∑ i, p i * ∑ l ∈ tails s i, wt p l
        ≤ ∑ i, p i * (k * (∑ i ∈ T, p i) + if i ∈ T then 1 else 0) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i) (hp i)
      _ = ∑ i, p i * (k * (∑ i ∈ T, p i)) + ∑ i ∈ T, p i := by
          simp only [mul_add, Finset.sum_add_distrib]
          congr 1
          simp
      _ ≤ k * (∑ i ∈ T, p i) + ∑ i ∈ T, p i := by
          gcongr
          exact avgV_le hp hp1 hk _ fun _ => le_rfl
      _ = _ := by push_cast; ring

end OneStoryU
