import Mathlib

/-! # C1, first half: words, their inner product, and the contraction

A word is a list of natural numbers; the letter `n` stands for a piece of length `n + 1`.
There is no number of places here. -/

open Finset
open scoped ComplexConjugate

namespace OneStory

abbrev Word := List ℕ

/-- Total length of a word. -/
def wlen (w : Word) : ℕ := (w.map (· + 1)).sum

@[simp] lemma wlen_nil : wlen [] = 0 := rfl
@[simp] lemma wlen_cons (n : ℕ) (w : Word) : wlen (n :: w) = n + 1 + wlen w := by simp [wlen]
@[simp] lemma wlen_append (w w' : Word) : wlen (w ++ w') = wlen w + wlen w' := by simp [wlen]
@[simp] lemma wlen_reverse (w : Word) : wlen w.reverse = wlen w := by
  simp [wlen, List.sum_reverse]

/-- Finite combinations of words. -/
abbrev WV := Word →₀ ℂ

/-- The form `L(p* q)`. -/
noncomputable def ip (L : Word → ℝ) (p q : WV) : ℂ :=
  p.sum fun α a => q.sum fun β b => conj a * b * (L (α.reverse ++ β) : ℂ)

/-- What is known of the limiting functional. -/
structure WordFun (τ : ℝ) (L : Word → ℝ) : Prop where
  one : L [] = 1
  rev : ∀ w, L w.reverse = L w
  pos : ∀ p : WV, 0 ≤ (ip L p p).re
  letters : ∀ (J : ℕ) (T : Finset Word), (∀ w ∈ T, w.length = J) →
    ∑ w ∈ T, τ⁻¹ ^ wlen w * |L w| ≤ 1
  lengths : ∀ (k : ℕ) (T : Finset Word), (∀ w ∈ T, wlen w = k) → ∑ w ∈ T, |L w| ≤ τ ^ k

variable {τ : ℝ} {L : Word → ℝ}

lemma ip_add_left (p p' q : WV) : ip L (p + p') q = ip L p q + ip L p' q := by
  unfold ip
  rw [Finsupp.sum_add_index']
  · intro α; simp
  · intro α a b
    rw [← Finsupp.sum_add]
    simp only [map_add]
    exact Finsupp.sum_congr fun β _ => by ring

lemma ip_smul_left (r : ℂ) (p q : WV) : ip L (r • p) q = conj r * ip L p q := by
  unfold ip
  rw [Finsupp.sum_smul_index' (by intro; simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun α _ => ?_
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun β _ => ?_
  simp; ring

lemma ip_symm (h : ∀ w, L w.reverse = L w) (p q : WV) : conj (ip L q p) = ip L p q := by
  unfold ip
  simp only [Finsupp.sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  have := h (α.reverse ++ β)
  simp only [List.reverse_append, List.reverse_reverse] at this
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal, this]; ring

lemma ip_add_right (p q q' : WV) : ip L p (q + q') = ip L p q + ip L p q' := by
  unfold ip
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun α _ => ?_
  rw [Finsupp.sum_add_index']
  · intro; simp
  · intro β a b; ring

lemma ip_smul_right (r : ℂ) (p q : WV) : ip L p (r • q) = r * ip L p q := by
  unfold ip
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun α _ => ?_
  rw [Finsupp.sum_smul_index' (by intro; simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun β _ => ?_
  simp; ring

lemma ip_zero_left (q : WV) : ip L 0 q = 0 := by simp [ip]
lemma ip_zero_right (p : WV) : ip L p 0 = 0 := by simp [ip]

lemma ip_sum_left {ι : Type*} (s : Finset ι) (p : ι → WV) (q : WV) :
    ip L (∑ i ∈ s, p i) q = ∑ i ∈ s, ip L (p i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ip_add_left, ih]

lemma ip_sum_right {ι : Type*} (s : Finset ι) (p : WV) (q : ι → WV) :
    ip L p (∑ i ∈ s, q i) = ∑ i ∈ s, ip L p (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ip_add_right, ih]

lemma ip_single (α β : Word) (a b : ℂ) :
    ip L (Finsupp.single α a) (Finsupp.single β b) = conj a * b * (L (α.reverse ++ β) : ℂ) := by
  unfold ip
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

/-- The Cauchy-Schwarz inequality. -/
lemma ip_cs (h : WordFun τ L) (p q : WV) :
    ‖ip L p q‖ ^ 2 ≤ (ip L p p).re * (ip L q q).re := by
  let c : PreInnerProductSpace.Core ℂ WV :=
    { inner := ip L
      conj_inner_symm := fun x y => ip_symm h.rev x y
      re_inner_nonneg := h.pos
      add_left := ip_add_left
      smul_left := fun x y r => ip_smul_left r x y }
  have := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ WV _ _ _ c p q
  have e : ‖ip L q p‖ = ‖ip L p q‖ := by rw [← ip_symm h.rev p q, RCLike.norm_conj]
  calc ‖ip L p q‖ ^ 2 = ‖ip L p q‖ * ‖ip L q p‖ := by rw [e, sq]
    _ ≤ _ := this

/-! ### Putting letters in front -/

/-- Put the word `γ` in front. -/
noncomputable def pre (γ : Word) : WV →ₗ[ℂ] WV := Finsupp.lmapDomain ℂ ℂ (γ ++ ·)

lemma pre_single (γ β : Word) (b : ℂ) :
    pre γ (Finsupp.single β b) = Finsupp.single (γ ++ β) b := by
  simp [pre]

lemma pre_pre (γ γ' : Word) (p : WV) : pre γ (pre γ' p) = pre (γ ++ γ') p := by
  simp only [pre, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  congr 1
  funext w; simp

lemma pre_nil (p : WV) : pre [] p = p := by
  simp only [pre, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_id

lemma ip_pre_right (γ : Word) (p q : WV) : ip L p (pre γ q) =
    p.sum fun α a => q.sum fun β b => conj a * b * (L (α.reverse ++ (γ ++ β)) : ℂ) := by
  unfold ip
  refine Finsupp.sum_congr fun α _ => ?_
  rw [pre, Finsupp.lmapDomain_apply, Finsupp.sum_mapDomain_index]
  · intro; simp
  · intro β a b; ring

lemma ip_pre_left (γ : Word) (p q : WV) : ip L (pre γ p) q =
    p.sum fun α a => q.sum fun β b => conj a * b * (L (α.reverse ++ (γ.reverse ++ β)) : ℂ) := by
  unfold ip
  rw [pre, Finsupp.lmapDomain_apply, Finsupp.sum_mapDomain_index]
  · simp
  · intro; simp
  · intro β a b
    rw [← Finsupp.sum_add]
    simp only [map_add]
    exact Finsupp.sum_congr fun β _ => by ring

/-- The operator `W = Σ_{n < K} s^(n+1) w_n`. -/
noncomputable def opW (K : ℕ) (s : ℂ) (p : WV) : WV := ∑ n ∈ range K, s ^ (n + 1) • pre [n] p

lemma ip_opW (K : ℕ) (s : ℂ) (p q : WV) :
    ip L (opW K s p) q = ip L p (opW K (conj s) q) := by
  unfold opW
  rw [ip_sum_left, ip_sum_right]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ip_smul_left, ip_smul_right, ip_pre_left, ip_pre_right]
  simp

/-- `p, Wp, W'Wp, WW'Wp, ...` with `W'` the operator for `conj s`. -/
noncomputable def alt (K : ℕ) (s : ℂ) (p : WV) : ℕ → WV
  | 0 => p
  | j + 1 => opW K (if Even j then s else conj s) (alt K s p j)

lemma ip_alt (K : ℕ) (s : ℂ) (p : WV) (i j : ℕ) (h : Even (i + j)) :
    ip L (alt K s p (i + 1)) (alt K s p (j + 1)) = ip L (alt K s p i) (alt K s p (j + 2)) := by
  rw [alt, ip_opW, show j + 2 = (j + 1) + 1 from rfl, alt.eq_2 K s p (j + 1)]
  congr 2
  rw [Nat.even_add] at h
  by_cases hi : Even i
  · have hj := h.1 hi
    simp [hi, Nat.even_add_one, hj]
  · have hj : ¬ Even j := fun hj => hi (h.2 hj)
    simp [hi, Nat.even_add_one, hj]

lemma ip_alt_zero (K : ℕ) (s : ℂ) (p : WV) (i : ℕ) :
    ∀ j, Even (i + j) → ip L (alt K s p i) (alt K s p j) = ip L p (alt K s p (i + j)) := by
  induction i with
  | zero => intro j _; rw [Nat.zero_add]; rfl
  | succ i ih =>
    intro j hj
    cases j with
    | zero =>
      -- use symmetry of parity: move one letter to the right
      rw [alt.eq_2, ip_opW]
      have hi : ¬ Even i := by
        intro h; rw [Nat.add_zero, Nat.even_add_one] at hj; exact hj h
      have := ih 1 (by rw [Nat.even_add_one]; exact hi)
      simp only [hi, ite_false, Complex.conj_conj]
      have e : alt K s p 1 = opW K s p := by simp [alt]
      rw [e] at this
      rw [alt.eq_1, this, alt.eq_2]
      simp only [hi, ite_false]
    | succ j =>
      have h2 : Even (i + j) := by
        have : i + 1 + (j + 1) = i + j + 2 := by ring
        rw [this] at hj
        simpa [Nat.even_add] using hj
      rw [ip_alt K s p i j h2, ih (j + 2) (by simpa [← add_assoc, Nat.even_add] using h2)]
      congr 2
      ring

/-! ### The powers stay bounded -/

/-- After `j` steps every word has got `j` new letters in front, with small coefficients. -/
lemma alt_expand (K : ℕ) (s : ℂ) (hs : ‖s‖ ≤ τ⁻¹) (p : WV) (j : ℕ) :
    ∃ (T : Finset Word) (d : Word → ℂ), (∀ γ ∈ T, γ.length = j) ∧
      (∀ γ ∈ T, ‖d γ‖ ≤ τ⁻¹ ^ wlen γ) ∧ alt K s p j = ∑ γ ∈ T, d γ • pre γ p := by
  classical
  induction j with
  | zero => exact ⟨{[]}, fun _ => 1, by simp, by simp, by simp [alt, pre_nil]⟩
  | succ j ih =>
    obtain ⟨T, d, h1, h2, h3⟩ := ih
    set r : ℂ := if Even j then s else conj s with hr
    have hrn : ‖r‖ ≤ τ⁻¹ := by rw [hr]; split_ifs <;> simpa using hs
    refine ⟨(range K ×ˢ T).image fun x => x.1 :: x.2,
      fun w => r ^ (w.headD 0 + 1) * d w.tail, ?_, ?_, ?_⟩
    · intro γ hγ
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hγ
      simp [h1 _ (Finset.mem_product.1 hx).2]
    · intro γ hγ
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hγ
      simp only [List.headD_cons, List.tail_cons, norm_mul, norm_pow, wlen_cons, pow_add]
      have := h2 _ (Finset.mem_product.1 hx).2
      have h0 : 0 ≤ τ⁻¹ := (norm_nonneg _).trans hs
      gcongr
    · rw [Finset.sum_image (by
        intro x _ y _ h; simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2),
        Finset.sum_product]
      simp only [alt, ← hr, h3, opW, List.headD_cons, List.tail_cons, map_sum, map_smul, pre_pre,
        Finset.smul_sum, smul_smul, List.singleton_append]

lemma alt_bounded (h : WordFun τ L) (hτ : 0 < τ) (K : ℕ) (s : ℂ) (hs : ‖s‖ ≤ τ⁻¹) (p : WV) :
    ∃ C : ℝ, ∀ j, ‖ip L p (alt K s p j)‖ ≤ C := by
  classical
  refine ⟨∑ α ∈ p.support, ∑ β ∈ p.support, ‖p α‖ * ‖p β‖ * τ ^ (wlen α + wlen β), fun j => ?_⟩
  obtain ⟨T, d, h1, h2, h3⟩ := alt_expand (τ := τ) K s hs p j
  rw [h3, ip_sum_right]
  simp only [ip_smul_right, ip_pre_right, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  have key : ∑ γ ∈ T, τ⁻¹ ^ wlen γ * |L (α.reverse ++ (γ ++ β))| ≤ τ ^ (wlen α + wlen β) := by
    have hJ := h.letters (α.length + (j + β.length)) (T.image fun γ => α.reverse ++ (γ ++ β)) (by
      intro w hw
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hw
      simp [h1 γ hγ])
    rw [Finset.sum_image (by
      intro x _ y _ hxy; simpa using hxy)] at hJ
    calc ∑ γ ∈ T, τ⁻¹ ^ wlen γ * |L (α.reverse ++ (γ ++ β))|
        = τ ^ (wlen α + wlen β) * ∑ γ ∈ T, τ⁻¹ ^ wlen (α.reverse ++ (γ ++ β)) *
            |L (α.reverse ++ (γ ++ β))| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          have : τ ^ (wlen α + wlen β) * τ⁻¹ ^ (wlen α + wlen β) = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hτ.ne', one_pow]
          simp only [wlen_append, wlen_reverse]
          rw [show wlen α + (wlen γ + wlen β) = (wlen α + wlen β) + wlen γ by ring,
            pow_add τ⁻¹ (wlen α + wlen β)]
          linear_combination (-(τ⁻¹ ^ wlen γ * |L (α.reverse ++ (γ ++ β))|)) * this
      _ ≤ τ ^ (wlen α + wlen β) * 1 := by gcongr
      _ = _ := mul_one _
  calc ‖∑ γ ∈ T, d γ * (conj (p α) * p β * (L (α.reverse ++ (γ ++ β)) : ℂ))‖
      ≤ ∑ γ ∈ T, ‖p α‖ * ‖p β‖ * (τ⁻¹ ^ wlen γ * |L (α.reverse ++ (γ ++ β))|) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ hγ => ?_)
        rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
        have := mul_le_mul_of_nonneg_right (h2 γ hγ)
          (by positivity : 0 ≤ ‖p α‖ * ‖p β‖ * |L (α.reverse ++ (γ ++ β))|)
        linarith
    _ = ‖p α‖ * ‖p β‖ * ∑ γ ∈ T, τ⁻¹ ^ wlen γ * |L (α.reverse ++ (γ ++ β))| := by
        rw [Finset.mul_sum]
    _ ≤ _ := by gcongr

/-- A bounded log-convex sequence does not grow in its first step. -/
lemma logconvex_bounded (b : ℕ → ℝ) (h0 : ∀ j, 0 ≤ b j) (h1 : ∀ j, b (j + 1) ^ 2 ≤ b j * b (j + 2))
    (C : ℝ) (hC : ∀ j, b j ≤ C) : b 1 ≤ b 0 := by
  by_contra hlt
  push Not at hlt
  have hb0 : 0 < b 0 := by
    rcases eq_or_lt_of_le (h0 0) with h | h
    · have := h1 0
      rw [← h, zero_mul] at this
      nlinarith
    · exact h
  have hq : 1 < b 1 / b 0 := (one_lt_div hb0).2 hlt
  have hstep : ∀ j, 0 < b j ∧ b 1 / b 0 * b j ≤ b (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨hb0, by rw [div_mul_cancel₀ _ hb0.ne']⟩
    | succ j ih =>
      have hp : 0 < b (j + 1) := lt_of_lt_of_le (by have := ih.1; positivity) ih.2
      refine ⟨hp, ?_⟩
      have h2 := h1 j
      have h3 : b 1 / b 0 * b (j + 1) * b j ≤ b (j + 2) * b j := by
        calc b 1 / b 0 * b (j + 1) * b j = b (j + 1) * (b 1 / b 0 * b j) := by ring
          _ ≤ b (j + 1) * b (j + 1) := by gcongr; exact ih.2
          _ = b (j + 1) ^ 2 := by ring
          _ ≤ _ := by linarith
      exact le_of_mul_le_mul_right h3 ih.1
  have hgrow : ∀ j, (b 1 / b 0) ^ j * b 0 ≤ b j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc (b 1 / b 0) ^ (j + 1) * b 0 = b 1 / b 0 * ((b 1 / b 0) ^ j * b 0) := by ring
        _ ≤ b 1 / b 0 * b j := by gcongr
        _ ≤ _ := (hstep j).2
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / b 0) hq
  have := hgrow n
  rw [div_lt_iff₀ hb0] at hn
  linarith [hC n]

/-- **Claim 2 of Step 3.** `W` is a contraction for `|s| ≤ 1/τ`. -/
theorem opW_contraction (h : WordFun τ L) (hτ : 0 < τ) (K : ℕ) (s : ℂ) (hs : ‖s‖ ≤ τ⁻¹) (p : WV) :
    (ip L (opW K s p) (opW K s p)).re ≤ (ip L p p).re := by
  obtain ⟨C, hC⟩ := alt_bounded h hτ K s hs p
  have := logconvex_bounded (fun j => (ip L (alt K s p j) (alt K s p j)).re) (fun j => h.pos _)
    (fun j => ?_) C (fun j => ?_)
  · simpa [alt] using this
  · show (ip L (alt K s p (j + 1)) (alt K s p (j + 1))).re ^ 2 ≤ _
    rw [ip_alt K s p j j (by simp)]
    refine le_trans ?_ (ip_cs h _ _)
    rw [← sq_abs]
    gcongr
    exact Complex.abs_re_le_norm _
  · show (ip L (alt K s p j) (alt K s p j)).re ≤ C
    rw [ip_alt_zero K s p j j (by simp)]
    exact (Complex.re_le_norm _).trans (hC _)

end OneStory
