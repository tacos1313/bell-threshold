import LDual
import LWordsB
import LWalks

/-! # C4, first half: the functional on words at finite `N` -/

open Finset

namespace OneStory

variable {N : ℕ}

/-! ### Lists without repetition -/

/-- All lists of different places. -/
def nd (N : ℕ) : Finset (List (Fin N)) :=
  (univ : Finset {l : List (Fin N) // l.Nodup}).image Subtype.val

@[simp] lemma mem_nd {l : List (Fin N)} : l ∈ nd N ↔ l.Nodup := by simp [nd]

lemma card_orders (S : Finset (Fin N)) :
    ((nd N).filter fun l => l.toFinset = S).card = S.card.factorial := by
  have : (nd N).filter (fun l => l.toFinset = S) = S.toList.permutations.toFinset := by
    ext l
    simp only [mem_filter, mem_nd, List.mem_toFinset, List.mem_permutations]
    constructor
    · rintro ⟨h1, h2⟩
      exact List.perm_of_nodup_nodup_toFinset_eq h1 S.nodup_toList (by simpa using h2)
    · intro h
      exact ⟨h.nodup_iff.2 S.nodup_toList, by rw [List.toFinset_eq_of_perm _ _ h]; simp⟩
  rw [this, List.toFinset_card_of_nodup (List.nodup_permutations _ S.nodup_toList),
    List.length_permutations, Finset.length_toList]

/-- Each set is walked in `|S|!` orders. -/
lemma sum_sets (g : Finset (Fin N) → ℝ) :
    ∑ S, g S = ∑ l ∈ nd N, g l.toFinset / l.length.factorial := by
  rw [← Finset.sum_fiberwise (nd N) (fun l => l.toFinset)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g S / S.card.factorial)]
  · rw [Finset.sum_const, card_orders, nsmul_eq_mul]
    have : (S.card.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · intro l hl
    simp only [mem_filter, mem_nd] at hl
    rw [← hl.2, List.toFinset_card_of_nodup hl.1]

/-! ### The local situation -/

/-- The points where the score has little weight. -/
def Gd (f : Ans N → Ans N → ℝ) (z : Ans N) : Prop := coef f ∅ z ≤ √N

/-- A score and a vector as in equation `eq:D`: on the support of `ψ` the weight is between `1`
and `√N`, and the weighted norm is `1`. -/
structure Loc (τ : ℝ) (N : ℕ) (f : Ans N → Ans N → ℝ) (ψ : Ans N → ℝ) : Prop where
  N_pos : 0 < N
  τ_pos : 0 < τ
  score : IsScore f
  supp : ∀ z, ψ z ≠ 0 → 1 ≤ coef f ∅ z ∧ coef f ∅ z ≤ √N
  norm : ∑ z, coef f ∅ z * ψ z ^ 2 = 1

/-- The size of `φ = √a ψ`. -/
noncomputable def phi (f : Ans N → Ans N → ℝ) (ψ : Ans N → ℝ) (z : Ans N) : ℝ :=
  √(coef f ∅ z) * |ψ z|

lemma phi_nonneg (f : Ans N → Ans N → ℝ) (ψ : Ans N → ℝ) (z : Ans N) : 0 ≤ phi f ψ z := by
  unfold phi; positivity

lemma coef_empty_nonneg {f : Ans N → Ans N → ℝ} (h : ∀ z x, 0 ≤ f z x) (z : Ans N) :
    0 ≤ coef f ∅ z := by
  unfold coef
  have := Finset.sum_nonneg fun x (_ : x ∈ univ) => h z x
  simp only [prod_empty, mul_one]
  positivity

lemma abs_coef_le {f : Ans N → Ans N → ℝ} (h : ∀ z x, 0 ≤ f z x) (S : Finset (Fin N))
    (z : Ans N) : |coef f S z| ≤ coef f ∅ z := by
  unfold coef
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ N)]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul, Finset.abs_prod, abs_of_nonneg (h z x)]
  simp [abs_sgn]

lemma abs_coef_le_sqrt {f : Ans N → Ans N → ℝ} (h : IsScore f) (S : Finset (Fin N)) (z : Ans N) :
    |coef f S z| ≤ √(coef f ∅ z) * √(coef f ∅ (flip z S)) := by
  have h1 := abs_coef_le h.nonneg S z
  have h2 := abs_coef_le h.nonneg S (flip z S)
  rw [h.symm] at h2
  rw [← Real.sqrt_mul (coef_empty_nonneg h.nonneg z)]
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul h1 h2 (abs_nonneg _) (coef_empty_nonneg h.nonneg z)

variable {τ : ℝ} {f : Ans N → Ans N → ℝ} {ψ : Ans N → ℝ}

lemma Loc.phi_sq (h : Loc τ N f ψ) : ∑ z, phi f ψ z ^ 2 = 1 := by
  rw [← h.norm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [phi, mul_pow, Real.sq_sqrt (coef_empty_nonneg h.score.nonneg z), sq_abs]

lemma Loc.abs_le_phi (h : Loc τ N f ψ) (z : Ans N) : |ψ z| ≤ phi f ψ z := by
  by_cases h0 : ψ z = 0
  · rw [h0, abs_zero]; exact phi_nonneg _ _ _
  · unfold phi
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_sqrt.2 (h.supp z h0).1)

open scoped Classical in
/-- All walks along different places with both ends in `G`. -/
noncomputable def Ef (f : Ans N → Ans N → ℝ) : Finset (Ans N × List (Fin N)) :=
  (univ ×ˢ nd N).filter fun x => Gd f x.1 ∧ Gd f (endp x.1 x.2)

lemma mem_Ef {x : Ans N × List (Fin N)} :
    x ∈ Ef f ↔ x.2.Nodup ∧ Gd f x.1 ∧ Gd f (endp x.1 x.2) := by simp [Ef]

open scoped Classical in
/-- The pattern of a walk. -/
noncomputable def patt (f : Ans N → Ans N → ℝ) (x : Ans N × List (Fin N)) : Word :=
  pat (Gd f) 0 x.1 x.2

/-- What a walk contributes. -/
noncomputable def term (v : ℝ) (f : Ans N → Ans N → ℝ) (ψ : Ans N → ℝ)
    (x : Ans N × List (Fin N)) : ℝ :=
  v ^ x.2.length * coef f x.2.toFinset x.1 * (ψ x.1 * ψ (endp x.1 x.2))

/-- The functional `L_N` of equation `eq:L`. -/
noncomputable def LN (v : ℝ) (f : Ans N → Ans N → ℝ) (ψ : Ans N → ℝ) (w : Word) : ℝ :=
  ∑ x ∈ (Ef f).filter (fun x => patt f x = w), term v f ψ x

lemma wlen_patt {x : Ans N × List (Fin N)} (hx : x ∈ Ef f) : wlen (patt f x) = x.2.length := by
  classical
  by_cases h : x.2 = []
  · simp [patt, h]
  · have := wlen_pat (Gd f) x.2 0 x.1 h (mem_Ef.1 hx).2.2
    rw [zero_add] at this
    unfold patt wlen
    convert this

lemma abs_term_le {v : ℝ} (hv : 0 ≤ v) (hf : IsScore f) {x : Ans N × List (Fin N)}
    (hx : x.2.Nodup) : |term v f ψ x| ≤ v ^ x.2.length * (phi f ψ x.1 * phi f ψ (endp x.1 x.2)) := by
  unfold term phi
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ v ^ x.2.length), mul_assoc]
  have h := abs_coef_le_sqrt hf x.2.toFinset x.1
  rw [← endp_nodup _ _ hx] at h
  have := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ |ψ x.1| * |ψ (endp x.1 x.2)|)
  have h2 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ v ^ x.2.length)
  refine h2.trans (le_of_eq ?_)
  ring

/-! ### Reading a walk backwards -/

/-- The walk read backwards. -/
def rv (x : Ans N × List (Fin N)) : Ans N × List (Fin N) := (endp x.1 x.2, x.2.reverse)

lemma rv_rv (x : Ans N × List (Fin N)) : rv (rv x) = x := by
  simp [rv]

lemma rv_mem {x : Ans N × List (Fin N)} (hx : x ∈ Ef f) : rv x ∈ Ef f := by
  rw [mem_Ef] at hx ⊢
  simp only [rv, endp_reverse, List.nodup_reverse]
  exact ⟨hx.1, hx.2.2, hx.2.1⟩

lemma patt_rv {x : Ans N × List (Fin N)} (hx : x ∈ Ef f) : patt f (rv x) = (patt f x).reverse := by
  classical
  exact pat_reverse _ _ _ (mem_Ef.1 hx).2.1 (mem_Ef.1 hx).2.2

lemma term_rv (v : ℝ) (hf : IsScore f) {x : Ans N × List (Fin N)} (hx : x.2.Nodup) :
    term v f ψ (rv x) = term v f ψ x := by
  unfold term
  simp only [rv, endp_reverse, List.length_reverse, List.toFinset_reverse]
  rw [endp_nodup _ _ hx, hf.symm]; ring

lemma sum_rv (Q : Ans N × List (Fin N) → Prop) [DecidablePred Q]
    (hQ : ∀ x ∈ Ef f, Q x → Q (rv x)) (g : Ans N × List (Fin N) → ℝ) :
    ∑ x ∈ (Ef f).filter Q, g (rv x) = ∑ x ∈ (Ef f).filter Q, g x := by
  refine Finset.sum_bij' (fun x _ => rv x) (fun x _ => rv x) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx; rw [mem_filter] at hx ⊢; exact ⟨rv_mem hx.1, hQ x hx.1 hx.2⟩
  · intro x hx; rw [mem_filter] at hx ⊢; exact ⟨rv_mem hx.1, hQ x hx.1 hx.2⟩
  · intro x _; exact rv_rv x
  · intro x _; exact rv_rv x

/-- `L_N` does not change when the word is reversed. -/
lemma LN_rev (v : ℝ) (hf : IsScore f) (w : Word) : LN v f ψ w.reverse = LN v f ψ w := by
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

lemma walk_bound (h : Loc τ N f ψ) (Q : Ans N × List (Fin N) → Prop) [DecidablePred Q]
    (hQ : ∀ x ∈ Ef f, Q x → Q (rv x))
    (hK : ∀ (z : Ans N) (s : Finset (List (Fin N))), (∀ l ∈ s, (z, l) ∈ Ef f ∧ Q (z, l)) →
      ∑ l ∈ s, (N : ℝ)⁻¹ ^ l.length ≤ 1) :
    ∑ x ∈ (Ef f).filter Q, (N : ℝ)⁻¹ ^ x.2.length * (phi f ψ x.1 * phi f ψ (endp x.1 x.2)) ≤ 1 := by
  classical
  have h1 : ∑ x ∈ (Ef f).filter Q, (N : ℝ)⁻¹ ^ x.2.length * phi f ψ x.1 ^ 2 ≤ 1 := by
    rw [← Finset.sum_fiberwise ((Ef f).filter Q) (fun x => x.1), ← h.phi_sq]
    refine Finset.sum_le_sum fun z _ => ?_
    have e : ∑ x ∈ ((Ef f).filter Q).filter (fun x => x.1 = z),
        (N : ℝ)⁻¹ ^ x.2.length * phi f ψ x.1 ^ 2 =
        (∑ l ∈ (((Ef f).filter Q).filter (fun x => x.1 = z)).image Prod.snd,
          (N : ℝ)⁻¹ ^ l.length) * phi f ψ z ^ 2 := by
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
  have h2 := sum_rv Q hQ fun x => (N : ℝ)⁻¹ ^ x.2.length * phi f ψ x.1 ^ 2
  simp only [rv, List.length_reverse] at h2
  have h3 : ∑ x ∈ (Ef f).filter Q, (N : ℝ)⁻¹ ^ x.2.length * (phi f ψ x.1 * phi f ψ (endp x.1 x.2)) ≤
      ∑ x ∈ (Ef f).filter Q, ((N : ℝ)⁻¹ ^ x.2.length * phi f ψ x.1 ^ 2 +
        (N : ℝ)⁻¹ ^ x.2.length * phi f ψ (endp x.1 x.2) ^ 2) / 2 := by
    refine Finset.sum_le_sum fun x _ => ?_
    have : 0 ≤ (N : ℝ)⁻¹ ^ x.2.length := by positivity
    nlinarith [mul_nonneg this (sq_nonneg (phi f ψ x.1 - phi f ψ (endp x.1 x.2)))]
  rw [← Finset.sum_div, Finset.sum_add_distrib, h2] at h3
  linarith

lemma v_pow (h : Loc τ N f ψ) (k : ℕ) : (τ / N) ^ k = τ ^ k * (N : ℝ)⁻¹ ^ k := by
  rw [div_eq_mul_inv, mul_pow]

lemma Loc.v_nonneg (h : Loc τ N f ψ) : 0 ≤ τ / N := by
  have := h.τ_pos; positivity

/-- The bound (J). -/
lemma LN_letters (h : Loc τ N f ψ) (J : ℕ) (T : Finset Word) (hT : ∀ w ∈ T, w.length = J) :
    ∑ w ∈ T, τ⁻¹ ^ wlen w * |LN (τ / N) f ψ w| ≤ 1 := by
  classical
  have hb := walk_bound h (fun x => (patt f x).length = J)
    (fun x hx hJ => by rw [patt_rv hx, List.length_reverse, hJ])
    (fun z s hs => kraft (Gd f) (∑ l ∈ s, l.length) 0 J z s fun l hl =>
      ⟨Or.inr (mem_Ef.1 (hs l hl).1).2.2, by simpa [patt] using (hs l hl).2,
        Finset.single_le_sum (f := fun l : List (Fin N) => l.length) (fun _ _ => Nat.zero_le _) hl⟩)
  refine le_trans ?_ hb
  have h1 : ∀ w ∈ T, τ⁻¹ ^ wlen w * |LN (τ / N) f ψ w| ≤
      ∑ x ∈ ((Ef f).filter fun x => (patt f x).length = J).filter (fun x => patt f x = w),
        (N : ℝ)⁻¹ ^ x.2.length * (phi f ψ x.1 * phi f ψ (endp x.1 x.2)) := by
    intro w hw
    have e : ((Ef f).filter fun x => (patt f x).length = J).filter (fun x => patt f x = w) =
        (Ef f).filter (fun x => patt f x = w) := by
      ext x
      simp only [mem_filter, and_assoc, and_congr_right_iff, and_iff_right_iff_imp]
      rintro - rfl
      exact hT _ hw
    rw [e]
    have hτ := h.τ_pos
    calc τ⁻¹ ^ wlen w * |LN (τ / N) f ψ w| ≤ τ⁻¹ ^ wlen w *
        ∑ x ∈ (Ef f).filter (fun x => patt f x = w), |term (τ / N) f ψ x| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨hx', rfl⟩ := mem_filter.1 hx
          rw [wlen_patt hx']
          have := abs_term_le (ψ := ψ) h.v_nonneg h.score (mem_Ef.1 hx').1
          have h2 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ τ⁻¹ ^ x.2.length)
          refine h2.trans (le_of_eq ?_)
          rw [v_pow h]
          have : τ⁻¹ ^ x.2.length * τ ^ x.2.length = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hτ.ne', one_pow]
          linear_combination ((N : ℝ)⁻¹ ^ x.2.length * (phi f ψ x.1 * phi f ψ (endp x.1 x.2))) * this
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_fiberwise_eq_sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => ?_
  have := phi_nonneg f ψ x.1
  have := phi_nonneg f ψ (endp x.1 x.2)
  positivity

/-- The bound (K). -/
lemma LN_lengths (h : Loc τ N f ψ) (k : ℕ) (T : Finset Word) (hT : ∀ w ∈ T, wlen w = k) :
    ∑ w ∈ T, |LN (τ / N) f ψ w| ≤ τ ^ k := by
  classical
  have hτ := h.τ_pos
  have hb := walk_bound h (fun x => x.2.length = k)
    (fun x hx hJ => by simpa [rv] using hJ)
    (fun z s hs => count_le k s fun l hl => (hs l hl).2)
  have h1 : ∀ w ∈ T, |LN (τ / N) f ψ w| ≤
      ∑ x ∈ ((Ef f).filter fun x => x.2.length = k).filter (fun x => patt f x = w),
        τ ^ k * ((N : ℝ)⁻¹ ^ x.2.length * (phi f ψ x.1 * phi f ψ (endp x.1 x.2))) := by
    intro w hw
    have e : ((Ef f).filter fun x => x.2.length = k).filter (fun x => patt f x = w) =
        (Ef f).filter (fun x => patt f x = w) := by
      ext x
      simp only [mem_filter, and_assoc, and_congr_right_iff, and_iff_right_iff_imp]
      rintro hx rfl
      rw [← wlen_patt hx, hT _ hw]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    obtain ⟨hx', rfl⟩ := mem_filter.1 hx
    refine (abs_term_le h.v_nonneg h.score (mem_Ef.1 hx').1).trans (le_of_eq ?_)
    rw [v_pow h, ← wlen_patt hx', hT _ hw]; ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_fiberwise_eq_sum_filter, ← Finset.mul_sum]
  refine mul_le_of_le_one_right (by positivity) (le_trans ?_ hb)
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => ?_
  have := phi_nonneg f ψ x.1
  have := phi_nonneg f ψ (endp x.1 x.2)
  positivity

/-- `L_N(1) = 1`. -/
lemma LN_one (h : Loc τ N f ψ) (v : ℝ) : LN v f ψ [] = 1 := by
  classical
  rw [← h.norm]
  unfold LN
  have e : (Ef f).filter (fun x => patt f x = []) =
      (univ.filter fun z => Gd f z).image fun z => (z, ([] : List (Fin N))) := by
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
  · simp only [term, List.length_nil, pow_zero, one_mul, List.toFinset_nil, endp_nil]; ring
  · by_cases h0 : ψ z = 0
    · simp [h0]
    · exact absurd (h.supp z h0).2 hz

/-! ### The expansion -/

lemma mom_LN (v : ℝ) (k : ℕ) :
    mom (LN v f ψ) k = ∑ x ∈ (Ef f).filter (fun x => x.2.length = k), term v f ψ x := by
  classical
  unfold mom LN
  rw [Finset.sum_fiberwise_eq_sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_ofLen, and_congr_right_iff]
  intro hx
  rw [wlen_patt hx]

/-- Equation `eq:expand`. -/
lemma form_eq (h : Loc τ N f ψ) (v : ℝ) :
    form v f ψ = ∑' k : ℕ, mom (LN v f ψ) k / k.factorial := by
  classical
  have h1 : form v f ψ = ∑ x ∈ Ef f, term v f ψ x / x.2.length.factorial := by
    unfold form
    have e : ∀ z, ∑ S : Finset (Fin N), v ^ S.card * coef f S z * (ψ z * ψ (flip z S)) =
        ∑ l ∈ nd N, term v f ψ (z, l) / l.length.factorial := by
      intro z
      rw [sum_sets]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [mem_nd] at hl
      simp only [term]
      rw [endp_nodup _ _ hl, List.toFinset_card_of_nodup hl]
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
  have hlen : ∀ x ∈ Ef f, x.2.length ∈ range (N + 1) := by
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

end OneStory
