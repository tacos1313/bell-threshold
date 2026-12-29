import LWords

/-! # C1, second half: `Re(1 + 2 Σ m_k s^k) ≥ 0` for `|s| < 1/τ`, up to a small tail -/

open Finset
open scoped ComplexConjugate

namespace OneStory

lemma finite_wlen_le (K : ℕ) : {w : Word | wlen w ≤ K}.Finite := by
  induction K with
  | zero =>
    refine (Set.finite_singleton ([] : Word)).subset fun w hw => ?_
    cases w with
    | nil => rfl
    | cons n w => simp at hw
  | succ K ih =>
    refine ((Set.finite_singleton ([] : Word)).union
      (Set.Finite.image2 (fun n (w : Word) => n :: w) (Set.finite_le_nat K) ih)).subset fun w hw => ?_
    cases w with
    | nil => left; rfl
    | cons n w =>
      right
      simp only [Set.mem_setOf_eq, wlen_cons] at hw
      exact ⟨n, by simp; omega, w, by simp; omega, rfl⟩

/-- All words of length at most `K`. -/
noncomputable def upTo (K : ℕ) : Finset Word := (finite_wlen_le K).toFinset

@[simp] lemma mem_upTo {K : ℕ} {w : Word} : w ∈ upTo K ↔ wlen w ≤ K := by simp [upTo]

/-- All words of length `k`. -/
noncomputable def ofLen (k : ℕ) : Finset Word := (upTo k).filter fun w => wlen w = k

@[simp] lemma mem_ofLen {k : ℕ} {w : Word} : w ∈ ofLen k ↔ wlen w = k := by
  simp only [ofLen, mem_filter, mem_upTo]; omega

/-- `m_k`: the sum of `L` over the words of length `k`. -/
noncomputable def mom (L : Word → ℝ) (k : ℕ) : ℝ := ∑ w ∈ ofLen k, L w

variable {τ : ℝ} {L : Word → ℝ}

lemma abs_mom_le (h : WordFun τ L) (k : ℕ) : |mom L k| ≤ τ ^ k :=
  (Finset.abs_sum_le_sum_abs _ _).trans (h.lengths k _ fun _ hw => mem_ofLen.1 hw)

lemma ofLen_zero : ofLen 0 = {[]} := by
  ext w
  cases w <;> simp

lemma mom_zero (h : WordFun τ L) : mom L 0 = 1 := by simp [mom, ofLen_zero, h.one]

/-- Sum over a finite set of words of `s^length`. -/
noncomputable def gen (s : ℂ) (T : Finset Word) : WV :=
  ∑ w ∈ T, s ^ wlen w • Finsupp.single w (1 : ℂ)

/-- Sums over pairs of words, one of them long, are small. -/
lemma pair_tail (h : WordFun τ L) (hτ : 0 < τ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r * τ ≤ 1) (K : ℕ)
    (A B : Finset Word) (hA : ∀ w ∈ A, wlen w ≤ K) (hB : ∀ w ∈ B, K < wlen w ∧ wlen w ≤ 2 * K) :
    ∑ α ∈ A, ∑ β ∈ B, r ^ wlen α * r ^ wlen β * |L (α.reverse ++ β)| ≤
      (K + 1) * (2 * K + 1) * (r * τ) ^ (K + 1) := by
  classical
  rw [← Finset.sum_product']
  have hm : ∀ x ∈ A ×ˢ B, (wlen x.1, wlen x.2) ∈ range (K + 1) ×ˢ range (2 * K + 1) := by
    intro x hx
    have h1 := hA _ (Finset.mem_product.1 hx).1
    have h2 := hB _ (Finset.mem_product.1 hx).2
    simp only [Finset.mem_product, Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  have hrτ : 0 ≤ r * τ := by positivity
  have hb : ∀ y ∈ range (K + 1) ×ˢ range (2 * K + 1),
      ∑ x ∈ (A ×ˢ B).filter (fun x => (wlen x.1, wlen x.2) = y),
        r ^ wlen x.1 * r ^ wlen x.2 * |L (x.1.reverse ++ x.2)| ≤ (r * τ) ^ (K + 1) := by
    rintro ⟨a, b⟩ -
    by_cases hbK : b ≤ K
    · rw [Finset.sum_eq_zero]
      · positivity
      · intro x hx
        simp only [mem_filter, Finset.mem_product, Prod.mk.injEq] at hx
        have := hB _ hx.1.2
        omega
    have hinj : Set.InjOn (fun x : Word × Word => x.1.reverse ++ x.2)
        ((A ×ˢ B).filter (fun x => (wlen x.1, wlen x.2) = (a, b)) : Finset (Word × Word)) := by
      rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy hxy
      simp only [coe_filter, Finset.mem_product, Prod.mk.injEq, Set.mem_setOf_eq] at hx hy hxy
      -- two words of the same length, one a prefix of the other, are equal
      have hpre : ∀ (u u' t t' : Word), u ++ t = u' ++ t' → wlen u = wlen u' → u = u' := by
        intro u
        induction u with
        | nil =>
          intro u' t t' _ h2
          cases u' with
          | nil => rfl
          | cons n u' => simp only [wlen_nil, wlen_cons] at h2; omega
        | cons n u ih =>
          intro u' t t' h1 h2
          cases u' with
          | nil => simp at h2
          | cons m u' =>
            simp only [List.cons_append, List.cons.injEq] at h1
            obtain ⟨rfl, h1⟩ := h1
            simp only [wlen_cons, add_right_inj] at h2
            rw [ih u' t t' h1 h2]
      have e1 : x1.reverse = y1.reverse := hpre _ _ _ _ hxy (by simp; omega)
      rw [e1, List.append_cancel_left_eq] at hxy
      rw [List.reverse_inj] at e1
      rw [e1, hxy]
    have hl := h.lengths (a + b) (((A ×ˢ B).filter
      (fun x => (wlen x.1, wlen x.2) = (a, b))).image fun x => x.1.reverse ++ x.2) (by
        intro w hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
        simp only [mem_filter, Prod.mk.injEq] at hx
        simp [hx.2.1, hx.2.2])
    rw [Finset.sum_image hinj] at hl
    calc _ = r ^ (a + b) * ∑ x ∈ (A ×ˢ B).filter (fun x => (wlen x.1, wlen x.2) = (a, b)),
          |L (x.1.reverse ++ x.2)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          simp only [mem_filter, Prod.mk.injEq] at hx
          rw [hx.2.1, hx.2.2, pow_add]
      _ ≤ r ^ (a + b) * τ ^ (a + b) := by gcongr
      _ = (r * τ) ^ (a + b) := by rw [mul_pow]
      _ ≤ _ := pow_le_pow_of_le_one hrτ hr1 (by omega)
  refine (Finset.sum_le_sum hb).trans ?_
  simp

/-- **Step 3 applied to one explicit combination.** -/
theorem poly_nonneg (h : WordFun τ L) (hτ : 0 < τ) {s : ℂ} (hs : ‖s‖ ≤ τ⁻¹) (K : ℕ) :
    -(2 * ((K + 1) * (2 * K + 1) * (‖s‖ * τ) ^ (K + 1))) ≤
      1 + 2 * (∑ k ∈ Icc 1 K, (mom L k : ℂ) * s ^ k).re := by
  classical
  set one : WV := Finsupp.single [] 1 with hone
  set C : Finset Word := (range K ×ˢ upTo K).image fun x => x.1 :: x.2 with hC
  set g : WV := gen s ((upTo K).erase []) with hg
  set t : WV := gen s (C \ upTo K) with ht
  have hh : gen s (upTo K) = g + one := by
    rw [hg, gen, gen, ← Finset.sum_erase_add _ _ (show ([] : Word) ∈ upTo K by simp)]
    simp [hone]
  have hWh : opW K s (gen s (upTo K)) = g + t := by
    have e1 : opW K s (gen s (upTo K)) = gen s C := by
      rw [hC, gen, gen, Finset.sum_image (by
        intro x _ y _ h; simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2),
        Finset.sum_product]
      simp only [opW, map_sum, map_smul, pre_single, Finset.smul_sum, smul_smul, wlen_cons,
        List.singleton_append, pow_add]
    rw [e1, hg, ht, gen, gen, gen]
    have hsub : (upTo K).erase [] = C ∩ upTo K := by
      ext w
      simp only [Finset.mem_erase, mem_upTo, Finset.mem_inter, hC, Finset.mem_image,
        Finset.mem_product, Finset.mem_range, Prod.exists]
      cases w with
      | nil => simp
      | cons n w =>
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, wlen_cons, List.cons.injEq,
          iff_and_self]
        intro hw
        exact ⟨n, w, ⟨by omega, by omega⟩, rfl, rfl⟩
    rw [hsub, Finset.inter_comm, add_comm]
    rw [← Finset.sum_sdiff (Finset.inter_subset_right : upTo K ∩ C ⊆ C)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w; simp
  have hcon := opW_contraction h hτ K s hs (gen s (upTo K))
  rw [hWh, hh] at hcon
  have ht0 := h.pos t
  have h11 : ip L one one = 1 := by rw [hone, ip_single]; simp [h.one]
  have hsymm : (ip L one g).re = (ip L g one).re := by
    rw [← ip_symm h.rev g one, Complex.conj_re]
  have hsymm' : (ip L t g).re = (ip L g t).re := by
    rw [← ip_symm h.rev g t, Complex.conj_re]
  simp only [ip_add_left, ip_add_right, Complex.add_re, h11, Complex.one_re, hsymm, hsymm'] at hcon
  -- the main term
  have hmain : (ip L g one).re = (∑ k ∈ Icc 1 K, (mom L k : ℂ) * s ^ k).re := by
    have e1 : ip L g one = ∑ w ∈ (upTo K).erase [], conj (s ^ wlen w) * (L w : ℂ) := by
      rw [hg, gen, ip_sum_left]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [ip_smul_left, hone, ip_single]
      simp [h.rev]
    have e2 : ∑ w ∈ (upTo K).erase [], conj (s ^ wlen w) * (L w : ℂ) =
        ∑ k ∈ Icc 1 K, conj (s ^ k) * (mom L k : ℂ) := by
      have hm : ∀ w ∈ (upTo K).erase [], wlen w ∈ Icc 1 K := by
        intro w hw
        cases w with
        | nil => simp at hw
        | cons n w => simp at hw ⊢; omega
      rw [← Finset.sum_fiberwise_of_maps_to hm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mom, Complex.ofReal_sum, Finset.mul_sum]
      have : ((upTo K).erase []).filter (fun w => wlen w = k) = ofLen k := by
        ext w
        simp only [Finset.mem_Icc] at hk
        cases w with
        | nil => simp; omega
        | cons n w => simp; omega
      rw [this]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [mem_ofLen.1 hw]
    rw [e1, e2, ← Complex.conj_re, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  -- the tail
  have htail : ‖ip L g t‖ ≤ (K + 1) * (2 * K + 1) * (‖s‖ * τ) ^ (K + 1) := by
    refine le_trans ?_ (pair_tail h hτ (norm_nonneg s) ?_ K ((upTo K).erase []) (C \ upTo K) ?_ ?_)
    · rw [hg, ht, gen, gen, ip_sum_left]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
      rw [ip_sum_right]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
      rw [ip_smul_left, ip_smul_right, ip_single]
      simp [mul_assoc]
    · rwa [← le_div_iff₀ hτ, one_div]
    · intro w hw; exact mem_upTo.1 (Finset.mem_of_mem_erase hw)
    · intro w hw
      simp only [hC, Finset.mem_sdiff, Finset.mem_image, Finset.mem_product, Finset.mem_range,
        mem_upTo, Prod.exists] at hw
      obtain ⟨⟨n, u, ⟨h1, h2⟩, rfl⟩, h3⟩ := hw
      simp only [wlen_cons] at h3 ⊢
      omega
  have h5 := (abs_le.1 (Complex.abs_re_le_norm (ip L g t))).1
  rw [← hmain]
  linarith

end OneStory
