import Mathlib

/-! # Joining pair distributions along a forest

`Q` is a real weight on all assignments `V → T`, possibly negative, of total `1`. If its marginals at
single vertices and at the edges of a forest are nonnegative, a probability distribution has the same
marginals there. (Special case of Vorob'ev's theorem.) -/

open Finset

namespace OneStory.Glue

variable {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]

/-- The marginal at one vertex. -/
def one (P : (V → T) → ℝ) (i : V) (s : T) : ℝ := ∑ f, P f * if f i = s then 1 else 0

/-- The marginal at two vertices. -/
def two (P : (V → T) → ℝ) (i j : V) (s t : T) : ℝ :=
  ∑ f, P f * ((if f i = s then 1 else 0) * if f j = t then 1 else 0)

lemma two_symm (P : (V → T) → ℝ) (i j : V) (s t : T) : two P i j s t = two P j i t s := by
  refine Finset.sum_congr rfl fun f _ => ?_
  ring

lemma sum_two (P : (V → T) → ℝ) (i j : V) (s : T) : ∑ t, two P i j s t = one P i s := by
  simp only [two]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [← Finset.mul_sum]
  simp

/-- Sums over assignments of a product over vertices. -/
lemma sum_prod (g : V → T → ℝ) : ∑ f : V → T, ∏ i, g i (f i) = ∏ i, ∑ s, g i s := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-! ### A forest with an edge has a leaf -/

lemma exists_leaf {G : SimpleGraph V} (hG : G.IsAcyclic) (hne : G ≠ ⊥) :
    ∃ l i, G.Adj l i ∧ ∀ k, G.Adj l k → k = i := by
  classical
  obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.1 hne
  let c := G.connectedComponentMk a
  have ha : a ∈ c := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  have hb : b ∈ c := c.mem_supp_of_adj_mem_supp ha hab
  have hT := hG.isTree_connectedComponent c
  have : Nontrivial c := ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab.ne (congrArg Subtype.val h)⟩
  have : Fintype c := Fintype.ofFinite _
  obtain ⟨⟨l, hl⟩, hd⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨⟨i, hi⟩, h1, h2⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hd
  refine ⟨l, i, (c.toSimpleGraph_adj hl hi).1 h1, fun k hk => ?_⟩
  have hk' : k ∈ c := c.mem_supp_of_adj_mem_supp hl hk
  exact congrArg Subtype.val (h2 ⟨k, hk'⟩ ((c.toSimpleGraph_adj hl hk').2 hk))

/-! ### Adding a leaf -/

/-- Forget the value at `l`, then draw it given the value at `i`. -/
def attach (P : (V → T) → ℝ) (K : T → T → ℝ) (i l : V) (f : V → T) : ℝ :=
  (∑ t, P (Function.update f l t)) * K (f i) (f l)

lemma sum_attach (P : (V → T) → ℝ) (K : T → T → ℝ) {i l : V} (hil : i ≠ l) (H : (V → T) → ℝ) :
    ∑ f, attach P K i l f * H f = ∑ g, P g * ∑ t, K (g i) t * H (Function.update g l t) := by
  simp only [attach, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ => (Function.update p.1 l p.2, p.1 l))
    (fun p _ => (Function.update p.1 l p.2, p.1 l)) (by simp) (by simp) (by simp) (by simp) ?_
  rintro ⟨f, t⟩ _
  simp [Function.update_of_ne hil, mul_assoc]

variable [Nonempty T]

/-- The conditional distribution `q(s,t) / Σ_t q(s,t)`, a point mass where this is `0/0`. -/
noncomputable def cond (q : T → T → ℝ) (s t : T) : ℝ :=
  if ∑ t, q s t = 0 then (if t = Classical.arbitrary T then 1 else 0) else q s t / ∑ t, q s t

lemma cond_nonneg {q : T → T → ℝ} (h : ∀ s t, 0 ≤ q s t) (s t : T) : 0 ≤ cond q s t := by
  unfold cond
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (h s t) (Finset.sum_nonneg fun t _ => h s t)

lemma sum_cond (q : T → T → ℝ) (s : T) : ∑ t, cond q s t = 1 := by
  unfold cond
  split_ifs with h
  · simp
  · rw [← Finset.sum_div, div_self h]

lemma mul_cond {q : T → T → ℝ} (h : ∀ s t, 0 ≤ q s t) (s t : T) :
    (∑ t, q s t) * cond q s t = q s t := by
  unfold cond
  split_ifs with h0 h1
  · rw [h0, zero_mul]
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun t _ => h s t).1 h0 t (mem_univ t)).symm
  · rw [h0, zero_mul]
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun t _ => h s t).1 h0 t (mem_univ t)).symm
  · exact mul_div_cancel₀ _ h0

/-- **Joining along a forest.** -/
theorem glue (Q : (V → T) → ℝ) (total : ∑ f, Q f = 1) (h1 : ∀ i s, 0 ≤ one Q i s)
    (G : SimpleGraph V) : G.IsAcyclic → (∀ i j, G.Adj i j → ∀ s t, 0 ≤ two Q i j s t) →
    ∃ P : (V → T) → ℝ, (∀ f, 0 ≤ P f) ∧ ∑ f, P f = 1 ∧ (∀ i s, one P i s = one Q i s) ∧
      ∀ i j, G.Adj i j → ∀ s t, two P i j s t = two Q i j s t := by
  induction G using WellFoundedLT.induction with
  | ind G ih =>
  intro hG h2
  by_cases hbot : G = ⊥
  · subst hbot
    have hq : ∀ i, ∑ s, one Q i s = 1 := by
      intro i
      simp only [one]
      rw [Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl fun f _ => ?_) total
      simp
    refine ⟨fun f => ∏ i, one Q i (f i), fun f => Finset.prod_nonneg fun i _ => h1 _ _, ?_, ?_, ?_⟩
    · rw [sum_prod, Finset.prod_eq_one fun i _ => hq i]
    · intro i s
      have : ∀ f : V → T, (∏ j, one Q j (f j)) * (if f i = s then 1 else 0) =
          ∏ j, one Q j (f j) * (if j = i then (if f j = s then 1 else 0) else 1) := by
        intro f
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ i, ite_eq_left (mem_univ i)]
      simp only [one] at this ⊢
      simp only [this]
      rw [sum_prod fun j r => (∑ f, Q f * if f j = r then 1 else 0) *
        (if j = i then (if r = s then 1 else 0) else 1)]
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simpa [hj, one] using hq j
      · simp
    · intro i j h
      exact absurd h (by simp)
  · obtain ⟨l, i, hli, huniq⟩ := exists_leaf hG hbot
    have hil : i ≠ l := hli.ne'
    have hle : G.deleteIncidenceSet l ≤ G := G.deleteIncidenceSet_le l
    have hlt : G.deleteIncidenceSet l < G := by
      refine lt_of_le_of_ne hle fun h => ?_
      have : (G.deleteIncidenceSet l).Adj l i := by rw [h]; exact hli
      exact (SimpleGraph.deleteIncidenceSet_adj.1 this).2.1 rfl
    obtain ⟨P, p0, p1, p2, p3⟩ := ih _ hlt (hG.anti hle) fun j k h => h2 j k (hle h)
    have q0 : ∀ s t, 0 ≤ two Q i l s t := h2 i l hli.symm
    have hi : ∀ r s, one Q i r * cond (two Q i l) r s = two Q i l r s := by
      intro r s
      rw [← sum_two Q i l r]
      exact mul_cond q0 r s
    -- the pair at the new edge
    have new : ∀ r s, two (attach P (cond (two Q i l)) i l) i l r s = two Q i l r s := by
      intro r s
      rw [two, sum_attach P _ hil, ← hi, ← p2, one, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hg : g i = r <;> simp [Function.update_of_ne hil, hg]
    -- nothing changes away from `l`
    have old : ∀ j k, j ≠ l → k ≠ l → ∀ r s,
        two (attach P (cond (two Q i l)) i l) j k r s = two P j k r s := by
      intro j k hj hk r s
      rw [two, sum_attach P _ hil, two]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [Function.update_of_ne hj, Function.update_of_ne hk]
      rw [← Finset.sum_mul, sum_cond, one_mul]
    refine ⟨attach P (cond (two Q i l)) i l, fun f => mul_nonneg
      (Finset.sum_nonneg fun t _ => p0 _) (cond_nonneg q0 _ _), ?_, ?_, ?_⟩
    · have := sum_attach P (cond (two Q i l)) hil fun _ => 1
      simpa [sum_cond, p1] using this
    · intro j s
      by_cases hj : j = l
      · subst hj
        rw [← sum_two _ j i s, ← sum_two Q j i s]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [two_symm, new, two_symm]
      · rw [← sum_two _ j i s, ← p2, ← sum_two P j i s]
        exact Finset.sum_congr rfl fun r _ => old j i hj hil s r
    · intro j k hjk s t
      by_cases hj : j = l
      · subst hj
        obtain rfl := huniq k hjk
        rw [two_symm, new, two_symm]
      · by_cases hk : k = l
        · subst hk
          obtain rfl := huniq j hjk.symm
          exact new s t
        · rw [old j k hj hk]
          exact p3 j k (SimpleGraph.deleteIncidenceSet_adj.2 ⟨hjk, hj, hk⟩) s t

end OneStory.Glue
