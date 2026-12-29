import SMain

/-! # C3, first half: walks and their patterns

A walk is a start `z` and a list of places, flipped one after the other. `pat G 0 z l` is the
pattern of the walk: the list of gaps between visits to `G` (the letter `n` stands for a gap of
length `n + 1`). -/

open Finset

namespace OneStory

variable {N : ℕ}

/-- Flip one place. -/
def step (z : Ans N) (i : Fin N) : Ans N := flip z {i}

/-- The end of a walk. -/
def endp (z : Ans N) (l : List (Fin N)) : Ans N := l.foldl step z

@[simp] lemma endp_nil (z : Ans N) : endp z [] = z := rfl
@[simp] lemma endp_cons (z : Ans N) (i : Fin N) (l : List (Fin N)) :
    endp z (i :: l) = endp (step z i) l := rfl
@[simp] lemma endp_append (z : Ans N) (l l' : List (Fin N)) :
    endp z (l ++ l') = endp (endp z l) l' := by simp [endp]
@[simp] lemma step_step (z : Ans N) (i : Fin N) : step (step z i) i = z := flip_flip z {i}

@[simp] lemma endp_reverse (z : Ans N) (l : List (Fin N)) : endp (endp z l) l.reverse = z := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih => simp [ih]

lemma endp_injective (l : List (Fin N)) : Function.Injective fun z => endp z l := by
  intro z z' h
  have := congrArg (fun y => endp y l.reverse) h
  simpa using this

lemma sum_endp {M : Type*} [AddCommMonoid M] (l : List (Fin N)) (g : Ans N → M) :
    ∑ z, g (endp z l) = ∑ z, g z :=
  Finset.sum_bij' (fun z _ => endp z l) (fun z _ => endp z l.reverse) (by simp) (by simp)
    (by simp) (fun z _ => by simpa using endp_reverse z l.reverse) (by simp)

lemma endp_nodup (z : Ans N) (l : List (Fin N)) (h : l.Nodup) : endp z l = flip z l.toFinset := by
  induction l generalizing z with
  | nil => simp [flip_empty]
  | cons i l ih =>
    rw [List.nodup_cons] at h
    rw [endp_cons, ih _ h.2]
    funext j
    by_cases hj : j = i
    · subst hj; simp [flip, step, h.1]
    · by_cases hl : j ∈ l <;> simp [flip, step, hj, hl]

/-! ### Patterns -/

/-- Gaps between visits to `G`; `c` steps have been made since the last visit. -/
def pat (G : Ans N → Prop) [DecidablePred G] : ℕ → Ans N → List (Fin N) → List ℕ
  | _, _, [] => []
  | c, z, i :: l => if G (step z i) then c :: pat G 0 (step z i) l else pat G (c + 1) (step z i) l

variable (G : Ans N → Prop) [DecidablePred G]

@[simp] lemma pat_nil (c : ℕ) (z : Ans N) : pat G c z [] = [] := rfl

lemma pat_cons (c : ℕ) (z : Ans N) (i : Fin N) (l : List (Fin N)) : pat G c z (i :: l) =
    if G (step z i) then c :: pat G 0 (step z i) l else pat G (c + 1) (step z i) l := rfl

lemma pat_append (l l' : List (Fin N)) (c : ℕ) (z : Ans N) (h : l ≠ [] ∨ c = 0)
    (hG : G (endp z l)) : pat G c z (l ++ l') = pat G c z l ++ pat G 0 (endp z l) l' := by
  induction l generalizing c z with
  | nil =>
    have : c = 0 := by simpa using h
    subst this; simp
  | cons i l ih =>
    rw [List.cons_append, pat_cons, pat_cons, endp_cons]
    split_ifs with hs
    · rw [ih 0 _ (Or.inr rfl) hG]; rfl
    · rw [ih (c + 1) _ (Or.inl ?_) hG]
      rintro rfl
      exact hs hG

lemma pat_split (m : List (Fin N)) (c : ℕ) (y : Ans N) (u w : List ℕ) (h : pat G c y m = u ++ w)
    (h0 : u ≠ [] ∨ (c = 0 ∧ G y)) : ∃ m1 m2, m = m1 ++ m2 ∧ pat G c y m1 = u ∧ G (endp y m1) ∧
      pat G 0 (endp y m1) m2 = w := by
  induction m generalizing c y u with
  | nil =>
    rw [pat_nil, eq_comm, List.append_eq_nil_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    have : c = 0 ∧ G y := by simpa using h0
    exact ⟨[], [], rfl, rfl, this.2, rfl⟩
  | cons i l ih =>
    cases u with
    | nil =>
      have h1 : c = 0 ∧ G y := by simpa using h0
      obtain ⟨rfl, h1⟩ := h1
      exact ⟨[], i :: l, rfl, rfl, h1, by simpa using h⟩
    | cons n u =>
      rw [pat_cons] at h
      split_ifs at h with hs
      · rw [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨m1, m2, rfl, e1, e2, e3⟩ := ih 0 _ _ h (Or.inr ⟨rfl, hs⟩)
        exact ⟨i :: m1, m2, rfl, by rw [pat_cons, if_pos hs, e1], e2, e3⟩
      · obtain ⟨m1, m2, rfl, e1, e2, e3⟩ := ih (c + 1) _ _ h (Or.inl (by simp))
        exact ⟨i :: m1, m2, rfl, by rw [pat_cons, if_neg hs, e1], e2, e3⟩

lemma pat_reverse_aux (l : List (Fin N)) (c : ℕ) (z : Ans N) (h : l ≠ []) (hG : G (endp z l)) :
    ∃ n u, pat G c z l = (c + n) :: u ∧ ∀ k, pat G 0 (endp z l) (l.reverse ++ k) =
      u.reverse ++ (if G z then n :: pat G 0 z k else pat G (n + 1) z k) := by
  induction l generalizing c z with
  | nil => exact absurd rfl h
  | cons i l ih =>
    rw [endp_cons] at hG
    by_cases hl : l = []
    · subst hl
      refine ⟨0, [], ?_, fun k => ?_⟩
      · rw [endp_nil] at hG
        rw [pat_cons, if_pos hG]; rfl
      · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
          endp_cons, endp_nil]
        rw [pat_cons, step_step]
    · by_cases hs : G (step z i)
      · obtain ⟨n, u, e1, e2⟩ := ih 0 (step z i) hl hG
        refine ⟨0, pat G 0 (step z i) l, by rw [pat_cons, if_pos hs, Nat.add_zero], fun k => ?_⟩
        rw [endp_cons, List.reverse_cons, List.append_assoc, List.singleton_append, e2, if_pos hs, e1,
          pat_cons, step_step]
        simp
      · obtain ⟨n, u, e1, e2⟩ := ih (c + 1) (step z i) hl hG
        refine ⟨n + 1, u, by rw [pat_cons, if_neg hs, e1]; congr 1; ring, fun k => ?_⟩
        rw [endp_cons, List.reverse_cons, List.append_assoc, List.singleton_append, e2, if_neg hs,
          pat_cons, step_step]

/-- Reading a walk backwards reverses its pattern. -/
lemma pat_reverse (l : List (Fin N)) (z : Ans N) (hz : G z) (hG : G (endp z l)) :
    pat G 0 (endp z l) l.reverse = (pat G 0 z l).reverse := by
  by_cases hl : l = []
  · subst hl; rfl
  · obtain ⟨n, u, e1, e2⟩ := pat_reverse_aux G l 0 z hl hG
    have := e2 []
    rw [List.append_nil, if_pos hz, pat_nil] at this
    rw [this, e1]; simp

lemma wlen_pat (l : List (Fin N)) (c : ℕ) (z : Ans N) (h : l ≠ []) (hG : G (endp z l)) :
    ((pat G c z l).map (· + 1)).sum = c + l.length := by
  induction l generalizing c z with
  | nil => exact absurd rfl h
  | cons i l ih =>
    rw [endp_cons] at hG
    rw [pat_cons]
    by_cases hl : l = []
    · subst hl
      rw [endp_nil] at hG
      simp [hG]
    · split_ifs with hs
      · rw [List.map_cons, List.sum_cons, ih 0 _ hl hG, List.length_cons]; ring
      · rw [ih (c + 1) _ hl hG, List.length_cons]; ring

lemma pat_ne_nil (l : List (Fin N)) (c : ℕ) (z : Ans N) (h : l ≠ []) (hG : G (endp z l)) :
    pat G c z l ≠ [] := by
  intro h0
  have := wlen_pat G l c z h hG
  rw [h0] at this
  have h1 := List.length_pos_iff.2 h
  simp only [List.map_nil, List.sum_nil] at this
  omega

/-! ### Counting -/

/-- The lists in `s` that start with `i`, without that first entry. -/
def tails (s : Finset (List (Fin N))) (i : Fin N) : Finset (List (Fin N)) :=
  (s.filter fun l => l.head? = some i).image List.tail

lemma mem_tails {s : Finset (List (Fin N))} {i : Fin N} {l : List (Fin N)} :
    l ∈ tails s i ↔ i :: l ∈ s := by
  simp only [tails, mem_image, mem_filter]
  constructor
  · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
    cases m with
    | nil => simp at h2
    | cons j m => simp at h2; subst h2; exact h1
  · intro h; exact ⟨i :: l, ⟨h, rfl⟩, rfl⟩

lemma sum_tails (s : Finset (List (Fin N))) (hs : [] ∉ s) (g : List (Fin N) → ℝ) :
    ∑ l ∈ s, g l = ∑ i, ∑ l ∈ tails s i, g (i :: l) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => x.1 :: x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i, l⟩ h
    simp only [mem_sigma, mem_univ, true_and] at h
    exact mem_tails.1 h
  · rintro ⟨i, l⟩ _ ⟨j, m⟩ _ h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  · intro l hl
    cases l with
    | nil => exact absurd hl hs
    | cons i l => exact ⟨⟨i, l⟩, by simpa using mem_tails.2 hl, rfl⟩

lemma sum_tails_pow (s : Finset (List (Fin N))) (hs : [] ∉ s) :
    ∑ l ∈ s, (N : ℝ)⁻¹ ^ l.length =
      ∑ i, (N : ℝ)⁻¹ * ∑ l ∈ tails s i, (N : ℝ)⁻¹ ^ l.length := by
  rw [sum_tails s hs]
  simp only [List.length_cons, pow_succ', ← Finset.mul_sum]

lemma avg_le {c : ℝ} (hc : 0 ≤ c) (g : Fin N → ℝ) (h : ∀ i, g i ≤ c) :
    ∑ i, (N : ℝ)⁻¹ * g i ≤ c := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0; simpa using hc
  · rw [← Finset.mul_sum]
    have h1 : ∑ i, g i ≤ N * c := by
      have := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin N))) => h i
      simpa using this
    have hN : (0 : ℝ) < N := by exact_mod_cast h0
    rw [inv_mul_le_iff₀ hN]; exact h1

/-- **Kraft's inequality for walks.** From a fixed start, the walks that end in `G` at their `J`-th
visit have total chance at most `1`, whatever their lengths. -/
lemma kraft (M : ℕ) : ∀ (c J : ℕ) (z : Ans N) (s : Finset (List (Fin N))),
    (∀ l ∈ s, (l = [] ∨ G (endp z l)) ∧ (pat G c z l).length = J ∧ l.length ≤ M) →
      ∑ l ∈ s, (N : ℝ)⁻¹ ^ l.length ≤ 1 := by
  induction M with
  | zero =>
    intro c J z s h
    have : s ⊆ {[]} := fun l hl => by
      have := (h l hl).2.2
      simpa using this
    refine (Finset.sum_le_sum_of_subset_of_nonneg this fun _ _ _ => by positivity).trans ?_
    simp
  | succ M ih =>
    intro c J z s h
    by_cases hJ : J = 0
    · have : s ⊆ {[]} := fun l hl => by
        rw [Finset.mem_singleton]
        by_contra hne
        have h1 := h l hl
        have h2 := pat_ne_nil G l c z hne (h1.1.resolve_left hne)
        rw [hJ, List.length_eq_zero_iff] at h1
        exact h2 h1.2.1
      refine (Finset.sum_le_sum_of_subset_of_nonneg this fun _ _ _ => by positivity).trans ?_
      simp
    · have hn : [] ∉ s := fun hn => hJ (by simpa using (h _ hn).2.1.symm)
      rw [sum_tails_pow s hn]
      refine avg_le zero_le_one _ fun i => ?_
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

/-- Lists of a fixed length have total chance at most `1`. -/
lemma count_le (k : ℕ) (s : Finset (List (Fin N))) (h : ∀ l ∈ s, l.length = k) :
    ∑ l ∈ s, (N : ℝ)⁻¹ ^ l.length ≤ 1 := by
  induction k generalizing s with
  | zero =>
    have : s ⊆ {[]} := fun l hl => by
      have := h l hl
      simpa using this
    refine (Finset.sum_le_sum_of_subset_of_nonneg this fun _ _ _ => by positivity).trans ?_
    simp
  | succ k ih =>
    have hn : [] ∉ s := fun hn => by simpa using h _ hn
    rw [sum_tails_pow s hn]
    refine avg_le zero_le_one _ fun i => ih _ fun l hl => ?_
    simpa using h _ (mem_tails.1 hl)

/-- Lists of length `k` that meet a set `T` have total chance at most `k |T| / N`. -/
lemma meet_le (T : Finset (Fin N)) (k : ℕ) (s : Finset (List (Fin N)))
    (h : ∀ l ∈ s, l.length = k ∧ ∃ i ∈ l, i ∈ T) :
    ∑ l ∈ s, (N : ℝ)⁻¹ ^ l.length ≤ k * T.card * (N : ℝ)⁻¹ := by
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
    rw [sum_tails_pow s hn]
    have h1 : ∀ i, ∑ l ∈ tails s i, (N : ℝ)⁻¹ ^ l.length ≤
        k * T.card * (N : ℝ)⁻¹ + if i ∈ T then 1 else 0 := by
      intro i
      split_ifs with hi
      · have := count_le k (tails s i) fun l hl => by simpa using (h _ (mem_tails.1 hl)).1
        have h2 : 0 ≤ (k : ℝ) * T.card * (N : ℝ)⁻¹ := by positivity
        linarith
      · rw [add_zero]
        refine ih _ fun l hl => ?_
        obtain ⟨g1, j, g2, g3⟩ := h _ (mem_tails.1 hl)
        refine ⟨by simpa using g1, j, ?_, g3⟩
        rcases List.mem_cons.1 g2 with rfl | g2
        · exact absurd g3 hi
        · exact g2
    calc ∑ i, (N : ℝ)⁻¹ * ∑ l ∈ tails s i, (N : ℝ)⁻¹ ^ l.length
        ≤ ∑ i, (N : ℝ)⁻¹ * (k * T.card * (N : ℝ)⁻¹ + if i ∈ T then 1 else 0) := by
          gcongr with i; exact h1 i
      _ = ∑ i : Fin N, (N : ℝ)⁻¹ * (k * T.card * (N : ℝ)⁻¹) + T.card * (N : ℝ)⁻¹ := by
          simp only [mul_add, Finset.sum_add_distrib]
          congr 1
          simp
      _ ≤ k * T.card * (N : ℝ)⁻¹ + T.card * (N : ℝ)⁻¹ := by
          gcongr
          exact avg_le (by positivity) _ fun _ => le_rfl
      _ = _ := by push_cast; ring

end OneStory
