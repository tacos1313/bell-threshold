import LPos
import UForm

/-! # Claim 1 of the paper for one member of the sequence, with an explicit error -/

open Finset
open scoped ComplexConjugate

namespace OneStoryU

open OneStory

variable {N : ℕ} {τ Q : ℝ} {v : Fin N → ℝ} {f : Ans N → Ans N → ℝ} {ψ : Ans N → ℝ}

open scoped Classical in
/-- Pairs of walks from a common start in `G`, with patterns `α` and `β`. -/
noncomputable def Tr (Q : ℝ) (f : Ans N → Ans N → ℝ) (α β : Word) :
    Finset (Ans N × (List (Fin N) × List (Fin N))) :=
  (univ ×ˢ (nd N ×ˢ nd N)).filter fun t =>
    ((t.1, t.2.1) ∈ Ef Q f ∧ patt Q f (t.1, t.2.1) = α) ∧
      ((t.1, t.2.2) ∈ Ef Q f ∧ patt Q f (t.1, t.2.2) = β)

lemma mem_Tr {α β : Word} {t : Ans N × (List (Fin N) × List (Fin N))} :
    t ∈ Tr Q f α β ↔ ((t.1, t.2.1) ∈ Ef Q f ∧ patt Q f (t.1, t.2.1) = α) ∧
      ((t.1, t.2.2) ∈ Ef Q f ∧ patt Q f (t.1, t.2.2) = β) := by
  classical
  simp only [Tr, mem_filter, Finset.mem_product, mem_univ, true_and, mem_nd, and_iff_right_iff_imp]
  exact fun h => ⟨(mem_Ef.1 h.1.1).1, (mem_Ef.1 h.2.1).1⟩

/-- What a pair of walks contributes. -/
noncomputable def pterm (v : Fin N → ℝ) (f : Ans N → Ans N → ℝ) (ψ : Ans N → ℝ)
    (t : Ans N × (List (Fin N) × List (Fin N))) : ℝ :=
  wt v t.2.1 * wt v t.2.2 * cc f t.1 t.2.1 t.2.2 * (ψ (endp t.1 t.2.1) * ψ (endp t.1 t.2.2))

/-- Disjoint pairs give `L_N(α* β)` exactly. -/
lemma disjoint_part (v : Fin N → ℝ) (hf : IsScore f) (α β : Word)
    [DecidablePred fun t : Ans N × (List (Fin N) × List (Fin N)) => t.2.1.Disjoint t.2.2] :
    ∑ t ∈ (Tr Q f α β).filter (fun t => t.2.1.Disjoint t.2.2), pterm v f ψ t =
      LN Q v f ψ (α.reverse ++ β) := by
  classical
  unfold LN
  refine Finset.sum_bij (fun t _ => (endp t.1 t.2.1, t.2.1.reverse ++ t.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨z, l, l'⟩ ht
    simp only [mem_filter, mem_Tr] at ht
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := ht
    have g1 := mem_Ef.1 h1
    have g3 := mem_Ef.1 h3
    simp only at g1 g3 h5
    simp only [mem_filter, mem_Ef, endp_append, endp_reverse]
    refine ⟨⟨?_, g1.2.2, g3.2.2⟩, ?_⟩
    · rw [List.nodup_append']
      refine ⟨List.nodup_reverse.2 g1.1, g3.1, fun a ha hb => h5 (List.mem_reverse.1 ha) hb⟩
    · have e1 := patt_rv h1
      rw [h2] at e1
      unfold patt rv at e1
      unfold patt at h4 ⊢
      simp only at e1 h4 ⊢
      rw [pat_append _ _ _ _ _ (Or.inr rfl) (by rw [endp_reverse]; exact g1.2.1), endp_reverse, e1,
        h4]
  · rintro ⟨z, l, l'⟩ ht ⟨y, m, m'⟩ ht' h
    simp only [mem_filter, mem_Tr] at ht ht'
    simp only [Prod.mk.injEq] at h
    have e1 : l.length = m.length := by
      have h1 := wlen_patt ht.1.1.1
      have h2 := wlen_patt ht'.1.1.1
      rw [ht.1.1.2] at h1
      rw [ht'.1.1.2] at h2
      simp only at h1 h2
      omega
    obtain ⟨h1, h2⟩ := List.append_inj h.2 (by simpa using e1)
    rw [List.reverse_inj] at h1
    subst h1 h2
    have := endp_injective l h.1
    rw [this]
  · rintro ⟨y, m⟩ hm
    simp only [mem_filter] at hm
    obtain ⟨hm1, hm2⟩ := hm
    have g := mem_Ef.1 hm1
    simp only at g
    obtain ⟨m1, m2, rfl, e1, e2, e3⟩ :=
      pat_split (Gd Q f) m 0 y α.reverse β hm2 (Or.inr ⟨rfl, g.2.1⟩)
    have hn := List.nodup_append'.1 g.1
    have hEf : (y, m1) ∈ Ef Q f := mem_Ef.2 ⟨hn.1, g.2.1, e2⟩
    refine ⟨(endp y m1, m1.reverse, m2), ?_, ?_⟩
    · simp only [mem_filter, mem_Tr]
      refine ⟨⟨⟨rv_mem hEf, ?_⟩, mem_Ef.2 ⟨hn.2.1, e2, by simpa using g.2.2⟩, e3⟩, ?_⟩
      · have := patt_rv hEf
        unfold patt at this
        unfold patt
        simp only [rv] at this ⊢
        rw [this, e1, List.reverse_reverse]
      · exact fun a ha hb => hn.2.2 (List.mem_reverse.1 ha) hb
    · simp
  · rintro ⟨z, l, l'⟩ ht
    simp only [mem_filter, mem_Tr] at ht
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := ht
    have g1 := mem_Ef.1 h1
    simp only at g1 h5
    simp only [pterm, term, endp_append, endp_reverse, wt_append, wt_reverse]
    rw [cc_disjoint _ _ _ h5, List.toFinset_append, List.toFinset_reverse, endp_nodup z l g1.1,
      hf.indep _ _ _ Finset.subset_union_left]

/-- Pairs of lists of lengths `a`, `b` that share a place have small total weight. -/
lemma meeting_count (h : Loc τ Q v f ψ) (a b : ℕ) :
    ∑ q ∈ (nd N ×ˢ nd N).filter (fun q : List (Fin N) × List (Fin N) =>
      q.1.length = a ∧ q.2.length = b ∧ ∃ i ∈ q.2, i ∈ q.1.toFinset),
        wt (pr τ v) q.1 * wt (pr τ v) q.2 ≤ a * b * (τ⁻¹ * Q⁻¹) := by
  classical
  have hτ := h.τ_pos
  have hQ := h.Q_pos
  have hp : ∀ i, pr τ v i ≤ τ⁻¹ * Q⁻¹ := by
    intro i
    rw [pr, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (h.v_le i) (by positivity)
  have e : ∑ q ∈ (nd N ×ˢ nd N).filter (fun q : List (Fin N) × List (Fin N) =>
        q.1.length = a ∧ q.2.length = b ∧ ∃ i ∈ q.2, i ∈ q.1.toFinset),
          wt (pr τ v) q.1 * wt (pr τ v) q.2 =
      ∑ l ∈ (nd N).filter (fun l => l.length = a), wt (pr τ v) l *
        ∑ l' ∈ (nd N).filter (fun l' => l'.length = b ∧ ∃ i ∈ l', i ∈ l.toFinset),
          wt (pr τ v) l' := by
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_filter]
    split_ifs with hl
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l' _ => ?_
      simp only [hl, true_and]
      split_ifs <;> simp
    · simp [hl]
  rw [e]
  have hin : ∀ l ∈ (nd N).filter (fun l => l.length = a), wt (pr τ v) l *
        ∑ l' ∈ (nd N).filter (fun l' => l'.length = b ∧ ∃ i ∈ l', i ∈ l.toFinset),
          wt (pr τ v) l' ≤ wt (pr τ v) l * (a * b * (τ⁻¹ * Q⁻¹)) := by
    intro l hl
    simp only [mem_filter, mem_nd] at hl
    refine mul_le_mul_of_nonneg_left ?_ (h.wtp l)
    refine (meetV_le h.pr_nonneg h.pr_sum l.toFinset b _
      (fun l' hl' => (mem_filter.1 hl').2)).trans ?_
    have h1 : ∑ i ∈ l.toFinset, pr τ v i ≤ a * (τ⁻¹ * Q⁻¹) := by
      have := Finset.sum_le_sum fun i (_ : i ∈ l.toFinset) => hp i
      rwa [Finset.sum_const, List.toFinset_card_of_nodup hl.1, hl.2, nsmul_eq_mul] at this
    calc (b : ℝ) * ∑ i ∈ l.toFinset, pr τ v i ≤ b * (a * (τ⁻¹ * Q⁻¹)) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hin).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (by positivity)
    (countV_le h.pr_nonneg h.pr_sum a _ fun l hl => (mem_filter.1 hl).2)

/-- Pairs that share a place contribute little. -/
lemma meeting_part (h : Loc τ Q v f ψ) (α β : Word)
    [DecidablePred fun t : Ans N × (List (Fin N) × List (Fin N)) => ¬ t.2.1.Disjoint t.2.2] :
    |∑ t ∈ (Tr Q f α β).filter (fun t => ¬ t.2.1.Disjoint t.2.2), pterm v f ψ t| ≤
      τ ^ (wlen α + wlen β) * (wlen α * wlen β) * τ⁻¹ * (√Q)⁻¹ := by
  classical
  have hQ := h.Q_pos
  have hτ := h.τ_pos
  have hcount := meeting_count h (wlen α) (wlen β)
  set a := wlen α with ha
  set b := wlen β with hb
  -- the pairs of lists
  set M : Finset (List (Fin N) × List (Fin N)) := (nd N ×ˢ nd N).filter fun q =>
    q.1.length = a ∧ q.2.length = b ∧ ∃ i ∈ q.2, i ∈ q.1.toFinset with hM
  have hsub : (Tr Q f α β).filter (fun t => ¬ t.2.1.Disjoint t.2.2) ⊆ univ ×ˢ M := by
    rintro ⟨z, l, l'⟩ ht
    simp only [mem_filter, mem_Tr] at ht
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := ht
    have w1 := wlen_patt h1
    have w3 := wlen_patt h3
    rw [h2] at w1
    rw [h4] at w3
    simp only [hM, Finset.mem_product, mem_univ, mem_filter, mem_nd, true_and]
    refine ⟨⟨(mem_Ef.1 h1).1, (mem_Ef.1 h3).1⟩, w1.symm, w3.symm, ?_⟩
    simp only [List.Disjoint, not_forall] at h5
    obtain ⟨i, h6, h7, -⟩ := h5
    exact ⟨i, h7, by simpa using h6⟩
  have hbd : ∀ t ∈ (Tr Q f α β).filter (fun t => ¬ t.2.1.Disjoint t.2.2), |pterm v f ψ t| ≤
      √Q * τ ^ (a + b) * (wt (pr τ v) t.2.1 * wt (pr τ v) t.2.2) *
        (phi f ψ (endp t.1 t.2.1) * phi f ψ (endp t.1 t.2.2)) := by
    rintro ⟨z, l, l'⟩ ht
    have hm := hsub ht
    simp only [hM, Finset.mem_product, mem_univ, mem_filter, true_and] at hm
    simp only [mem_filter, mem_Tr] at ht
    have hz : coef f ∅ z ≤ √Q := (mem_Ef.1 ht.1.1.1).2.1
    simp only [pterm]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (wt_nonneg h.v_nonneg l),
      abs_of_nonneg (wt_nonneg h.v_nonneg l'), h.wt_eq l, h.wt_eq l', hm.2.1, hm.2.2.1]
    have k1 := (abs_cc_le h.score.nonneg z l l').trans hz
    have k2 := h.abs_le_phi (endp z l)
    have k3 := h.abs_le_phi (endp z l')
    have k4 := phi_nonneg f ψ (endp z l)
    have k5 := h.wtp l
    have k6 := h.wtp l'
    calc τ ^ a * wt (pr τ v) l * (τ ^ b * wt (pr τ v) l') * |cc f z l l'| *
          (|ψ (endp z l)| * |ψ (endp z l')|)
        ≤ τ ^ a * wt (pr τ v) l * (τ ^ b * wt (pr τ v) l') * √Q *
          (phi f ψ (endp z l) * phi f ψ (endp z l')) := by
          gcongr
      _ = _ := by rw [pow_add]; ring
  have hz : ∀ l l' : List (Fin N), ∑ z, phi f ψ (endp z l) * phi f ψ (endp z l') ≤ 1 := by
    intro l l'
    have e1 := sum_endp l fun z => phi f ψ z ^ 2
    have e2 := sum_endp l' fun z => phi f ψ z ^ 2
    rw [h.phi_sq] at e1 e2
    have : ∑ z, phi f ψ (endp z l) * phi f ψ (endp z l') ≤
        ∑ z, (phi f ψ (endp z l) ^ 2 + phi f ψ (endp z l') ^ 2) / 2 :=
      Finset.sum_le_sum fun z _ => by
        nlinarith [sq_nonneg (phi f ψ (endp z l) - phi f ψ (endp z l'))]
    rw [← Finset.sum_div, Finset.sum_add_distrib, e1, e2] at this
    linarith
  have hw : ∀ q : List (Fin N) × List (Fin N), 0 ≤ wt (pr τ v) q.1 * wt (pr τ v) q.2 :=
    fun q => mul_nonneg (h.wtp _) (h.wtp _)
  calc |∑ t ∈ (Tr Q f α β).filter (fun t => ¬ t.2.1.Disjoint t.2.2), pterm v f ψ t|
      ≤ ∑ t ∈ (Tr Q f α β).filter (fun t => ¬ t.2.1.Disjoint t.2.2), _ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hbd)
    _ ≤ ∑ t ∈ univ ×ˢ M, √Q * τ ^ (a + b) * (wt (pr τ v) t.2.1 * wt (pr τ v) t.2.2) *
            (phi f ψ (endp t.1 t.2.1) * phi f ψ (endp t.1 t.2.2)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => ?_
        exact mul_nonneg (mul_nonneg (by positivity) (hw t.2))
          (mul_nonneg (phi_nonneg f ψ _) (phi_nonneg f ψ _))
    _ = ∑ q ∈ M, √Q * τ ^ (a + b) * (wt (pr τ v) q.1 * wt (pr τ v) q.2) *
          ∑ z, phi f ψ (endp z q.1) * phi f ψ (endp z q.2) := by
        rw [Finset.sum_product_right]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ q ∈ M, √Q * τ ^ (a + b) * (wt (pr τ v) q.1 * wt (pr τ v) q.2) := by
        refine Finset.sum_le_sum fun q _ => mul_le_of_le_one_right ?_ (hz _ _)
        exact mul_nonneg (by positivity) (hw q)
    _ = √Q * τ ^ (a + b) * ∑ q ∈ M, wt (pr τ v) q.1 * wt (pr τ v) q.2 := by
        rw [Finset.mul_sum]
    _ ≤ √Q * τ ^ (a + b) * (a * b * (τ⁻¹ * Q⁻¹)) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by
        have : √Q * Q⁻¹ = (√Q)⁻¹ := by
          rw [← div_eq_mul_inv, Real.sqrt_div_self', one_div]
        linear_combination (τ ^ (a + b) * (a * b) * τ⁻¹) * this

/-- The square that Claim 1 expands. -/
lemma square_expand (v : Fin N → ℝ) (p : WV) :
    ∑ z, (1 / 2 : ℝ) ^ N * ∑ x, f z x *
      Complex.normSq (∑ α ∈ p.support,
        ∑ l ∈ (nd N).filter (fun l => (z, l) ∈ Ef Q f ∧ patt Q f (z, l) = α),
          p α * ((wt v l * xl l x * ψ (endp z l) : ℝ) : ℂ)) =
      (∑ α ∈ p.support, ∑ β ∈ p.support, conj (p α) * p β *
        ((∑ t ∈ Tr Q f α β, pterm v f ψ t : ℝ) : ℂ)).re := by
  classical
  have hTr : ∀ (α β : Word) (g : Ans N × (List (Fin N) × List (Fin N)) → ℂ),
      ∑ t ∈ Tr Q f α β, g t =
        ∑ z, ∑ l ∈ (nd N).filter (fun l => (z, l) ∈ Ef Q f ∧ patt Q f (z, l) = α),
          ∑ l' ∈ (nd N).filter (fun l => (z, l) ∈ Ef Q f ∧ patt Q f (z, l) = β), g (z, l, l') := by
    intro α β g
    rw [Tr, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_filter]
    split_ifs with h1
    · refine Finset.sum_congr rfl fun l' _ => ?_
      simp only [h1, true_and, and_self]
    · refine Finset.sum_eq_zero fun l' _ => ?_
      simp only [h1, false_and, ite_false]
  rw [← Complex.ofReal_re (∑ z, (1 / 2 : ℝ) ^ N * ∑ x, _)]
  congr 1
  simp only [Complex.ofReal_sum, hTr, Finset.mul_sum]
  -- bring the sum over `z` to the front on the right
  have hR : ∀ g : Word → Word → Ans N → ℂ, ∑ α ∈ p.support, ∑ β ∈ p.support, ∑ z, g α β z =
      ∑ z, ∑ α ∈ p.support, ∑ β ∈ p.support, g α β z := by
    intro g
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
  rw [hR]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hx : ∀ x, (((1 / 2 : ℝ) ^ N * (f z x * Complex.normSq (∑ α ∈ p.support,
      ∑ l ∈ (nd N).filter (fun l => (z, l) ∈ Ef Q f ∧ patt Q f (z, l) = α),
        p α * ((wt v l * xl l x * ψ (endp z l) : ℝ) : ℂ))) : ℝ) : ℂ) =
      ∑ α ∈ p.support, ∑ β ∈ p.support,
        ∑ l ∈ (nd N).filter (fun l => (z, l) ∈ Ef Q f ∧ patt Q f (z, l) = α),
          ∑ l' ∈ (nd N).filter (fun l => (z, l) ∈ Ef Q f ∧ patt Q f (z, l) = β),
            conj (p α) * p β * ((wt v l * wt v l' * ((1 / 2) ^ N * (f z x *
              (xl l x * xl l' x))) * (ψ (endp z l) * ψ (endp z l')) : ℝ) : ℂ) := by
    intro x
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, map_sum,
      Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  simp only [hx]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [← Finset.mul_sum, ← Complex.ofReal_sum]
  congr 2
  simp only [pterm, cc]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]

/-- **Claim 1 for one member of the sequence.** -/
theorem LN_pos (h : Loc τ Q v f ψ) (p : WV) :
    -((∑ α ∈ p.support, ∑ β ∈ p.support, ‖p α‖ * ‖p β‖ *
        (τ ^ (wlen α + wlen β) * (wlen α * wlen β) * τ⁻¹)) * (√Q)⁻¹) ≤
      (ip (LN Q v f ψ) p p).re := by
  classical
  have hsq := square_expand (Q := Q) (f := f) (ψ := ψ) v p
  have h0 : 0 ≤ (∑ α ∈ p.support, ∑ β ∈ p.support, conj (p α) * p β *
        ((∑ t ∈ Tr Q f α β, pterm v f ψ t : ℝ) : ℂ)).re := by
    rw [← hsq]
    refine Finset.sum_nonneg fun z _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
    exact mul_nonneg (h.score.nonneg z x) (Complex.normSq_nonneg _)
  have hsplit : ∀ α β, ((∑ t ∈ Tr Q f α β, pterm v f ψ t : ℝ) : ℂ) =
      (LN Q v f ψ (α.reverse ++ β) : ℂ) +
        ((∑ t ∈ (Tr Q f α β).filter (fun t => ¬ t.2.1.Disjoint t.2.2), pterm v f ψ t : ℝ) : ℂ) := by
    intro α β
    rw [← Finset.sum_filter_add_sum_filter_not (Tr Q f α β) (fun t => t.2.1.Disjoint t.2.2),
      disjoint_part _ h.score]
    push_cast; rfl
  simp only [hsplit, mul_add, Finset.sum_add_distrib, Complex.add_re] at h0
  have he : ‖∑ α ∈ p.support, ∑ β ∈ p.support, conj (p α) * p β *
      ((∑ t ∈ (Tr Q f α β).filter (fun t => ¬ t.2.1.Disjoint t.2.2), pterm v f ψ t : ℝ) : ℂ)‖ ≤
      (∑ α ∈ p.support, ∑ β ∈ p.support, ‖p α‖ * ‖p β‖ *
        (τ ^ (wlen α + wlen β) * (wlen α * wlen β) * τ⁻¹)) * (√Q)⁻¹ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      mul_assoc _ _ (√Q)⁻¹]
    exact mul_le_mul_of_nonneg_left (meeting_part h α β) (by positivity)
  have h1 := (Complex.re_le_norm _).trans he
  have e : ip (LN Q v f ψ) p p = ∑ α ∈ p.support, ∑ β ∈ p.support, conj (p α) * p β *
      (LN Q v f ψ (α.reverse ++ β) : ℂ) := rfl
  rw [e]
  linarith

end OneStoryU
