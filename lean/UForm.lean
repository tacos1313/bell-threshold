import LForm
import UDual
import UWalks

/-! # The functional on words, for one member of the sequence

As in `onestory-large/LForm.lean`, with a weight for each place. The powers of `N` there are powers of
a number `Q` here; all that is asked of `Q` is `v i ≤ 1/Q`. -/

open Finset

namespace OneStoryU

open OneStory

variable {N : ℕ}

/-- The points where the score has little weight. -/
def Gd (Q : ℝ) (f : Ans N → Ans N → ℝ) (z : Ans N) : Prop := coef f ∅ z ≤ √Q

/-- The local situation: on the support of `ψ` the weight is between `1` and `√Q`, and the weighted
norm is `1`. -/
structure Loc (τ Q : ℝ) (v : Fin N → ℝ) (f : Ans N → Ans N → ℝ) (ψ : Ans N → ℝ) : Prop where
  Q_pos : 0 < Q
  τ_pos : 0 < τ
  v_nonneg : ∀ i, 0 ≤ v i
  v_le : ∀ i, v i ≤ Q⁻¹
  v_sum : ∑ i, v i ≤ τ
  score : IsScore f
  supp : ∀ z, ψ z ≠ 0 → 1 ≤ coef f ∅ z ∧ coef f ∅ z ≤ √Q
  norm : ∑ z, coef f ∅ z * ψ z ^ 2 = 1

variable {τ Q : ℝ} {v : Fin N → ℝ} {f : Ans N → Ans N → ℝ} {ψ : Ans N → ℝ}

/-- The chance of place `i`. -/
noncomputable def pr (τ : ℝ) (v : Fin N → ℝ) (i : Fin N) : ℝ := v i / τ

lemma Loc.pr_nonneg (h : Loc τ Q v f ψ) (i : Fin N) : 0 ≤ pr τ v i :=
  div_nonneg (h.v_nonneg i) h.τ_pos.le

lemma Loc.pr_sum (h : Loc τ Q v f ψ) : ∑ i, pr τ v i ≤ 1 := by
  simp only [pr]
  rw [← Finset.sum_div, div_le_one h.τ_pos]
  exact h.v_sum

lemma Loc.wt_eq (h : Loc τ Q v f ψ) (l : List (Fin N)) :
    wt v l = τ ^ l.length * wt (pr τ v) l := wt_scale h.τ_pos.ne' v l

lemma Loc.wtp (h : Loc τ Q v f ψ) (l : List (Fin N)) : 0 ≤ wt (pr τ v) l :=
  wt_nonneg h.pr_nonneg l

lemma Loc.phi_sq (h : Loc τ Q v f ψ) : ∑ z, phi f ψ z ^ 2 = 1 := by
  rw [← h.norm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [phi, mul_pow, Real.sq_sqrt (coef_empty_nonneg h.score.nonneg z), sq_abs]

lemma Loc.abs_le_phi (h : Loc τ Q v f ψ) (z : Ans N) : |ψ z| ≤ phi f ψ z := by
  by_cases h0 : ψ z = 0
  · rw [h0, abs_zero]; exact phi_nonneg _ _ _
  · unfold phi
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_sqrt.2 (h.supp z h0).1)

open scoped Classical in
/-- All walks along different places with both ends in `G`. -/
noncomputable def Ef (Q : ℝ) (f : Ans N → Ans N → ℝ) : Finset (Ans N × List (Fin N)) :=
  (univ ×ˢ nd N).filter fun x => Gd Q f x.1 ∧ Gd Q f (endp x.1 x.2)

lemma mem_Ef {x : Ans N × List (Fin N)} :
    x ∈ Ef Q f ↔ x.2.Nodup ∧ Gd Q f x.1 ∧ Gd Q f (endp x.1 x.2) := by simp [Ef]

open scoped Classical in
/-- The pattern of a walk. -/
noncomputable def patt (Q : ℝ) (f : Ans N → Ans N → ℝ) (x : Ans N × List (Fin N)) : Word :=
  pat (Gd Q f) 0 x.1 x.2

/-- What a walk contributes. -/
noncomputable def term (v : Fin N → ℝ) (f : Ans N → Ans N → ℝ) (ψ : Ans N → ℝ)
    (x : Ans N × List (Fin N)) : ℝ :=
  wt v x.2 * coef f x.2.toFinset x.1 * (ψ x.1 * ψ (endp x.1 x.2))

/-- The functional of equation (15) of the paper. -/
noncomputable def LN (Q : ℝ) (v : Fin N → ℝ) (f : Ans N → Ans N → ℝ) (ψ : Ans N → ℝ)
    (w : Word) : ℝ :=
  ∑ x ∈ (Ef Q f).filter (fun x => patt Q f x = w), term v f ψ x

lemma wlen_patt {x : Ans N × List (Fin N)} (hx : x ∈ Ef Q f) :
    wlen (patt Q f x) = x.2.length := by
  classical
  by_cases h : x.2 = []
  · simp [patt, h]
  · have := wlen_pat (Gd Q f) x.2 0 x.1 h (mem_Ef.1 hx).2.2
    rw [zero_add] at this
    unfold patt wlen
    convert this

lemma abs_term_le (hv : ∀ i, 0 ≤ v i) (hf : IsScore f) {x : Ans N × List (Fin N)}
    (hx : x.2.Nodup) : |term v f ψ x| ≤ wt v x.2 * (phi f ψ x.1 * phi f ψ (endp x.1 x.2)) := by
  have hw := wt_nonneg hv x.2
  unfold term phi
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw, mul_assoc]
  have h := abs_coef_le_sqrt hf x.2.toFinset x.1
  rw [← endp_nodup _ _ hx] at h
  have := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ |ψ x.1| * |ψ (endp x.1 x.2)|)
  have h2 := mul_le_mul_of_nonneg_left this hw
  refine h2.trans (le_of_eq ?_)
  ring

/-! ### Reading a walk backwards -/

lemma rv_mem {x : Ans N × List (Fin N)} (hx : x ∈ Ef Q f) : rv x ∈ Ef Q f := by
  rw [mem_Ef] at hx ⊢
  simp only [rv, endp_reverse, List.nodup_reverse]
  exact ⟨hx.1, hx.2.2, hx.2.1⟩

lemma patt_rv {x : Ans N × List (Fin N)} (hx : x ∈ Ef Q f) :
    patt Q f (rv x) = (patt Q f x).reverse := by
  classical
  exact pat_reverse _ _ _ (mem_Ef.1 hx).2.1 (mem_Ef.1 hx).2.2

lemma term_rv (v : Fin N → ℝ) (hf : IsScore f) {x : Ans N × List (Fin N)} (hx : x.2.Nodup) :
    term v f ψ (rv x) = term v f ψ x := by
  unfold term
  simp only [rv, endp_reverse, wt_reverse, List.toFinset_reverse]
  rw [endp_nodup _ _ hx, hf.symm]; ring

lemma sum_rv (R : Ans N × List (Fin N) → Prop) [DecidablePred R]
    (hR : ∀ x ∈ Ef Q f, R x → R (rv x)) (g : Ans N × List (Fin N) → ℝ) :
    ∑ x ∈ (Ef Q f).filter R, g (rv x) = ∑ x ∈ (Ef Q f).filter R, g x := by
  refine Finset.sum_bij' (fun x _ => rv x) (fun x _ => rv x) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx; rw [mem_filter] at hx ⊢; exact ⟨rv_mem hx.1, hR x hx.1 hx.2⟩
  · intro x hx; rw [mem_filter] at hx ⊢; exact ⟨rv_mem hx.1, hR x hx.1 hx.2⟩
  · intro x _; exact rv_rv x
  · intro x _; exact rv_rv x

/-- `L_N` does not change when the word is reversed. -/
lemma LN_rev (v : Fin N → ℝ) (hf : IsScore f) (w : Word) :
    LN Q v f ψ w.reverse = LN Q v f ψ w := by
  unfold LN
  refine Finset.sum_bij' (fun x _ => rv x) (fun x _ => rv x) ?_ ?_ ?_ ?_ ?_
  · intro x hx; rw [mem_filter] at hx ⊢
    exact ⟨rv_mem hx.1, by rw [patt_rv hx.1, hx.2, List.reverse_reverse]⟩
  · intro x hx; rw [mem_filter] at hx ⊢
    exact ⟨rv_mem hx.1, by rw [patt_rv hx.1, hx.2]⟩
  · intro x _; exact rv_rv x
  · intro x _; exact rv_rv x
  · intro x hx; rw [mem_filter] at hx
    exact (term_rv v hf (mem_Ef.1 hx.1).1).symm

/-! ### Bounds -/

lemma walk_bound (h : Loc τ Q v f ψ) (R : Ans N × List (Fin N) → Prop) [DecidablePred R]
    (hR : ∀ x ∈ Ef Q f, R x → R (rv x))
    (hK : ∀ (z : Ans N) (s : Finset (List (Fin N))), (∀ l ∈ s, (z, l) ∈ Ef Q f ∧ R (z, l)) →
      ∑ l ∈ s, wt (pr τ v) l ≤ 1) :
    ∑ x ∈ (Ef Q f).filter R, wt (pr τ v) x.2 * (phi f ψ x.1 * phi f ψ (endp x.1 x.2)) ≤ 1 := by
  classical
  have h1 : ∑ x ∈ (Ef Q f).filter R, wt (pr τ v) x.2 * phi f ψ x.1 ^ 2 ≤ 1 := by
    rw [← Finset.sum_fiberwise ((Ef Q f).filter R) (fun x => x.1), ← h.phi_sq]
    refine Finset.sum_le_sum fun z _ => ?_
    have e : ∑ x ∈ ((Ef Q f).filter R).filter (fun x => x.1 = z),
        wt (pr τ v) x.2 * phi f ψ x.1 ^ 2 =
        (∑ l ∈ (((Ef Q f).filter R).filter (fun x => x.1 = z)).image Prod.snd,
          wt (pr τ v) l) * phi f ψ z ^ 2 := by
      rw [Finset.sum_image, Finset.sum_mul]
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [(mem_filter.1 hx).2]
      · intro x hx y hy hxy
        have hx := (mem_filter.1 hx).2
        have hy := (mem_filter.1 hy).2
        exact Prod.ext (hx.trans hy.symm) hxy
    rw [e]
    refine mul_le_of_le_one_left (sq_nonneg _) (hK z _ fun l hl => ?_)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨hx', rfl⟩ := mem_filter.1 hx
    exact mem_filter.1 hx'
  have h2 := sum_rv R hR fun x => wt (pr τ v) x.2 * phi f ψ x.1 ^ 2
  simp only [rv, wt_reverse] at h2
  have h3 : ∑ x ∈ (Ef Q f).filter R, wt (pr τ v) x.2 * (phi f ψ x.1 * phi f ψ (endp x.1 x.2)) ≤
      ∑ x ∈ (Ef Q f).filter R, (wt (pr τ v) x.2 * phi f ψ x.1 ^ 2 +
        wt (pr τ v) x.2 * phi f ψ (endp x.1 x.2) ^ 2) / 2 := by
    refine Finset.sum_le_sum fun x _ => ?_
    nlinarith [mul_nonneg (h.wtp x.2) (sq_nonneg (phi f ψ x.1 - phi f ψ (endp x.1 x.2)))]
  rw [← Finset.sum_div, Finset.sum_add_distrib, h2] at h3
  linarith

/-- The bound (J). -/
lemma LN_letters (h : Loc τ Q v f ψ) (J : ℕ) (T : Finset Word) (hT : ∀ w ∈ T, w.length = J) :
    ∑ w ∈ T, τ⁻¹ ^ wlen w * |LN Q v f ψ w| ≤ 1 := by
  classical
  have hb := walk_bound h (fun x => (patt Q f x).length = J)
    (fun x hx hJ => by rw [patt_rv hx, List.length_reverse, hJ])
    (fun z s hs => kraftV (Gd Q f) h.pr_nonneg h.pr_sum (∑ l ∈ s, l.length) 0 J z s fun l hl =>
      ⟨Or.inr (mem_Ef.1 (hs l hl).1).2.2, by simpa [patt] using (hs l hl).2,
        Finset.single_le_sum (f := fun l : List (Fin N) => l.length) (fun _ _ => Nat.zero_le _) hl⟩)
  refine le_trans ?_ hb
  have h1 : ∀ w ∈ T, τ⁻¹ ^ wlen w * |LN Q v f ψ w| ≤
      ∑ x ∈ ((Ef Q f).filter fun x => (patt Q f x).length = J).filter (fun x => patt Q f x = w),
        wt (pr τ v) x.2 * (phi f ψ x.1 * phi f ψ (endp x.1 x.2)) := by
    intro w hw
    have e : ((Ef Q f).filter fun x => (patt Q f x).length = J).filter (fun x => patt Q f x = w) =
        (Ef Q f).filter (fun x => patt Q f x = w) := by
      ext x
      simp only [mem_filter, and_assoc, and_congr_right_iff, and_iff_right_iff_imp]
      rintro - rfl
      exact hT _ hw
    rw [e]
    have hτ := h.τ_pos
    calc τ⁻¹ ^ wlen w * |LN Q v f ψ w| ≤ τ⁻¹ ^ wlen w *
        ∑ x ∈ (Ef Q f).filter (fun x => patt Q f x = w), |term v f ψ x| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨hx', rfl⟩ := mem_filter.1 hx
          rw [wlen_patt hx']
          have := abs_term_le (ψ := ψ) h.v_nonneg h.score (mem_Ef.1 hx').1
          have h2 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ τ⁻¹ ^ x.2.length)
          refine h2.trans (le_of_eq ?_)
          rw [h.wt_eq]
          have : τ⁻¹ ^ x.2.length * τ ^ x.2.length = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hτ.ne', one_pow]
          linear_combination (wt (pr τ v) x.2 * (phi f ψ x.1 * phi f ψ (endp x.1 x.2))) * this
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_fiberwise_eq_sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => ?_
  exact mul_nonneg (h.wtp _) (mul_nonneg (phi_nonneg f ψ _) (phi_nonneg f ψ _))

/-- The bound (K). -/
lemma LN_lengths (h : Loc τ Q v f ψ) (k : ℕ) (T : Finset Word) (hT : ∀ w ∈ T, wlen w = k) :
    ∑ w ∈ T, |LN Q v f ψ w| ≤ τ ^ k := by
  classical
  have hτ := h.τ_pos
  have hb := walk_bound h (fun x => x.2.length = k)
    (fun x hx hJ => by simpa [rv] using hJ)
    (fun z s hs => countV_le h.pr_nonneg h.pr_sum k s fun l hl => (hs l hl).2)
  have h1 : ∀ w ∈ T, |LN Q v f ψ w| ≤
      ∑ x ∈ ((Ef Q f).filter fun x => x.2.length = k).filter (fun x => patt Q f x = w),
        τ ^ k * (wt (pr τ v) x.2 * (phi f ψ x.1 * phi f ψ (endp x.1 x.2))) := by
    intro w hw
    have e : ((Ef Q f).filter fun x => x.2.length = k).filter (fun x => patt Q f x = w) =
        (Ef Q f).filter (fun x => patt Q f x = w) := by
      ext x
      simp only [mem_filter, and_assoc, and_congr_right_iff, and_iff_right_iff_imp]
      rintro hx rfl
      rw [← wlen_patt hx, hT _ hw]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    obtain ⟨hx', rfl⟩ := mem_filter.1 hx
    refine (abs_term_le h.v_nonneg h.score (mem_Ef.1 hx').1).trans (le_of_eq ?_)
    rw [h.wt_eq, ← wlen_patt hx', hT _ hw]; ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_fiberwise_eq_sum_filter, ← Finset.mul_sum]
  refine mul_le_of_le_one_right (by positivity) (le_trans ?_ hb)
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => ?_
  exact mul_nonneg (h.wtp _) (mul_nonneg (phi_nonneg f ψ _) (phi_nonneg f ψ _))

/-- `L_N(1) = 1`. -/
lemma LN_one (h : Loc τ Q v f ψ) : LN Q v f ψ [] = 1 := by
  classical
  rw [← h.norm]
  unfold LN
  have e : (Ef Q f).filter (fun x => patt Q f x = []) =
      (univ.filter fun z => Gd Q f z).image fun z => (z, ([] : List (Fin N))) := by
    ext ⟨z, l⟩
    simp only [mem_filter, mem_image, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      have := wlen_patt h1
      rw [h2, wlen_nil] at this
      exact ⟨z, (mem_Ef.1 h1).2.1, rfl, (List.length_eq_zero_iff.1 this.symm).symm⟩
    · rintro ⟨z', h1, rfl, rfl⟩
      exact ⟨mem_Ef.2 ⟨List.nodup_nil, h1, h1⟩, rfl⟩
  rw [e, Finset.sum_image (by intro x _ y _ hxy; exact (Prod.mk.inj hxy).1), Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with hz
  · simp only [term, wt_nil, one_mul, List.toFinset_nil, endp_nil]; ring
  · by_cases h0 : ψ z = 0
    · simp [h0]
    · exact absurd (h.supp z h0).2 hz

/-! ### The expansion -/

lemma mom_LN (v : Fin N → ℝ) (k : ℕ) :
    mom (LN Q v f ψ) k = ∑ x ∈ (Ef Q f).filter (fun x => x.2.length = k), term v f ψ x := by
  classical
  unfold mom LN
  rw [Finset.sum_fiberwise_eq_sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_ofLen, and_congr_right_iff]
  intro hx
  rw [wlen_patt hx]

/-- Equation (16) of the paper. -/
lemma formV_eq (h : Loc τ Q v f ψ) :
    formV v f ψ = ∑' k : ℕ, mom (LN Q v f ψ) k / k.factorial := by
  classical
  have h1 : formV v f ψ = ∑ x ∈ Ef Q f, term v f ψ x / x.2.length.factorial := by
    unfold formV
    have e : ∀ z, ∑ S : Finset (Fin N), (∏ i ∈ S, v i) * coef f S z * (ψ z * ψ (flip z S)) =
        ∑ l ∈ nd N, term v f ψ (z, l) / l.length.factorial := by
      intro z
      rw [sum_sets]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [mem_nd] at hl
      simp only [term]
      rw [endp_nodup _ _ hl, wt_nodup v hl]
    simp only [e]
    rw [← Finset.sum_product', Ef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · have : ψ x.1 * ψ (endp x.1 x.2) = 0 := by
        by_contra h0
        rw [mul_eq_zero, not_or] at h0
        exact hx ⟨(h.supp _ h0.1).2, (h.supp _ h0.2).2⟩
      simp [term, this]
  have hlen : ∀ x ∈ Ef Q f, x.2.length ∈ range (N + 1) := by
    intro x hx
    have := (mem_Ef.1 hx).1.length_le_card
    simp at this ⊢
    omega
  rw [tsum_eq_sum (s := range (N + 1)), h1, ← Finset.sum_fiberwise_of_maps_to hlen]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [mom_LN, Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(mem_filter.1 hx).2]
  · intro k hk
    rw [mom_LN, Finset.sum_eq_zero, zero_div]
    intro x hx
    obtain ⟨hx', rfl⟩ := mem_filter.1 hx
    exact absurd (hlen x hx') hk

end OneStoryU
