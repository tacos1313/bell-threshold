import MMarg

/-! # Lemma 4(b),(c): the critical visibility is attained, and does not increase with `N` -/

open Finset Matrix
open scoped ComplexOrder

namespace OneStory

variable {N : ℕ}

/-! ### The condition is closed -/

lemma continuous_tableG {B : ℝ → Matrix Bool Bool ℂ} (hB : Continuous B)
    (ρ : Matrix (Ans N) (Ans N) ℂ) (S : Finset (Fin N)) (a : Ans N) :
    Continuous fun v => tableG (B v) ρ S a := by
  have hb : ∀ c d, Continuous fun v => B v c d := fun c d => hB.matrix_elem c d
  simp only [tableG, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, effectG, Matrix.of_apply]
  refine continuous_finsetSum _ fun y _ => continuous_finsetSum _ fun y' _ =>
    continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
  by_cases hi : i ∈ S
  · simp only [hi, ite_true, askG, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    exact continuous_const.mul (continuous_const.add (continuous_const.mul (hb _ _)))
  · simp only [hi, ite_false]
    exact continuous_const

/-- For one state: the `v` in `[0,1]` at which it has a story form a compact set. -/
lemma isCompact_story {B : ℝ → Matrix Bool Bool ℂ} (hB : Continuous B)
    (ρ : Matrix (Ans N) (Ans N) ℂ) :
    IsCompact {v : ℝ | (0 ≤ v ∧ v ≤ 1) ∧ ∃ P, IsStoryG (B v) ρ P} := by
  let C : Set (ℝ × (Ans N → Ans N → ℝ)) := {q | IsStoryG (B q.1) ρ q.2}
  have hP : ∀ z x, Continuous fun q : ℝ × (Ans N → Ans N → ℝ) => q.2 z x := fun z x =>
    (continuous_apply x).comp ((continuous_apply z).comp continuous_snd)
  have hC : IsClosed C := by
    have e : C = (⋂ z, ⋂ x, {q | 0 ≤ q.2 z x}) ∩ {q | ∑ z, ∑ x, q.2 z x = 1} ∩
        ⋂ S : Finset (Fin N), ⋂ a : Ans N,
          {q | ((∑ z, ∑ x, if seen S z x = a then q.2 z x else 0 : ℝ) : ℂ) = tableG (B q.1) ρ S a} := by
      ext q
      simp only [C, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨h.nonneg, h.total⟩, h.tables⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [e]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun z => isClosed_iInter fun x => isClosed_le continuous_const (hP z x)
    · exact isClosed_eq (continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun x _ => hP z x)
        continuous_const
    · refine isClosed_iInter fun S => isClosed_iInter fun a => isClosed_eq ?_
        ((continuous_tableG hB ρ S a).comp continuous_fst)
      refine Complex.continuous_ofReal.comp
        (continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun x _ => ?_)
      split_ifs
      · exact hP z x
      · exact continuous_const
  have hK : IsCompact ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : Ans N → Ans N → ℝ) 1) ∩ C) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right hC
  have e : {v : ℝ | (0 ≤ v ∧ v ≤ 1) ∧ ∃ P, IsStoryG (B v) ρ P} =
      Prod.fst '' ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : Ans N → Ans N → ℝ) 1) ∩ C) := by
    ext v
    constructor
    · rintro ⟨hv, P, hP⟩
      refine ⟨(v, P), ⟨⟨hv, fun z x => hP.nonneg z x, fun z x => ?_⟩, hP⟩, rfl⟩
      have h1 : P z x ≤ ∑ x, P z x :=
        Finset.single_le_sum (f := fun x => P z x) (fun x _ => hP.nonneg z x) (mem_univ x)
      have h2 : ∑ x, P z x ≤ ∑ z, ∑ x, P z x :=
        Finset.single_le_sum (f := fun z => ∑ x, P z x)
          (fun z _ => Finset.sum_nonneg fun x _ => hP.nonneg z x) (mem_univ z)
      simpa using h1.trans (h2.trans hP.total.le)
    · rintro ⟨⟨w, P⟩, ⟨⟨hw, -⟩, hP⟩, rfl⟩
      exact ⟨hw, P, hP⟩
  rw [e]
  exact hK.image continuous_fst

/-- With no weight on the second observable, `story ρ 0` is a story. -/
lemma allLocal_zero (N : ℕ) : AllLocal N 0 := fun ρ hρ =>
  one_story_exists N 0 le_rfl (by norm_num) ρ hρ

/-- The largest `v ∈ [0,1]` exists, for any second observable `v B₁`. -/
theorem greatest_exists (N : ℕ) (B₁ : Matrix Bool Bool ℂ) :
    IsGreatest {v : ℝ | 0 ≤ v ∧ v ≤ 1 ∧ AllLocalG N ((v : ℂ) • B₁)}
      (sSup {v : ℝ | 0 ≤ v ∧ v ≤ 1 ∧ AllLocalG N ((v : ℂ) • B₁)}) := by
  have hB : Continuous fun v : ℝ => (v : ℂ) • B₁ := Complex.continuous_ofReal.smul continuous_const
  have e : {v : ℝ | 0 ≤ v ∧ v ≤ 1 ∧ AllLocalG N ((v : ℂ) • B₁)} =
      Set.Icc 0 1 ∩ ⋂ ρ : Matrix (Ans N) (Ans N) ℂ, ⋂ _ : IsState ρ,
        {v : ℝ | (0 ≤ v ∧ v ≤ 1) ∧ ∃ P, IsStoryG ((v : ℂ) • B₁) ρ P} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_Icc, AllLocalG]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun ρ hρ => ⟨⟨h.1, h.2.1⟩, h.2.2 ρ hρ⟩⟩,
      fun h => ⟨h.1.1, h.1.2, fun ρ hρ => (h.2 ρ hρ).2⟩⟩
  have hc : IsCompact {v : ℝ | 0 ≤ v ∧ v ≤ 1 ∧ AllLocalG N ((v : ℂ) • B₁)} := by
    rw [e]
    exact isCompact_Icc.inter_right (isClosed_iInter fun ρ => isClosed_iInter fun _ =>
      (isCompact_story hB ρ).isClosed)
  refine hc.isGreatest_sSup ⟨0, le_rfl, zero_le_one, ?_⟩
  have := (allLocal_iff_G N 0).1 (allLocal_zero N)
  simpa using this

/-- A story for `v B₁` gives one for `v' B₁`, `0 ≤ v' ≤ v`. (Lemma 4(a), any second observable.) -/
theorem allLocalG_mono (B₁ : Matrix Bool Bool ℂ) {v v' : ℝ} (h0 : 0 ≤ v') (h1 : v' ≤ v)
    (h : AllLocalG N ((v : ℂ) • B₁)) : AllLocalG N ((v' : ℂ) • B₁) := by
  rcases eq_or_lt_of_le (h0.trans h1) with hv | hv
  · have : v' = v := by linarith
    exact this ▸ h
  · have hl : |v' / v| + |(0 : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), abs_zero, add_zero]
      exact (div_le_one hv).2 h1
    have := h.redone hl
    rw [smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ hv.ne'] at this
    simpa using this

/-! ### Lemma 4(b) -/

lemma vstar_eq (N : ℕ) :
    vstar N = sSup {v : ℝ | 0 ≤ v ∧ v ≤ 1 ∧ AllLocalG N ((v : ℂ) • pauliX)} := by
  simp only [vstar_def, allLocal_iff_G]

/-- **Lemma 4(b).** `v_*(N)` is the largest `v ∈ [0,1]` at which every `N`-place state has a story. -/
theorem vstar_isGreatest (N : ℕ) : IsGreatest {v | 0 ≤ v ∧ v ≤ 1 ∧ AllLocal N v} (vstar N) := by
  simp only [allLocal_iff_G, vstar_eq]
  exact greatest_exists N pauliX

lemma vstar_nonneg (N : ℕ) : 0 ≤ vstar N := (vstar_isGreatest N).1.1

lemma vstar_le_one (N : ℕ) : vstar N ≤ 1 := (vstar_isGreatest N).1.2.1

lemma allLocal_vstar (N : ℕ) : AllLocal N (vstar N) := (vstar_isGreatest N).1.2.2

/-- The `v ∈ [0,1]` in question are exactly the interval `[0, v_*(N)]`. -/
theorem allLocal_iff (N : ℕ) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : AllLocal N v ↔ v ≤ vstar N := by
  constructor
  · exact fun h => (vstar_isGreatest N).2 ⟨h0, h1, h⟩
  · intro h
    rw [allLocal_iff_G]
    exact allLocalG_mono pauliX h0 h ((allLocal_iff_G N _).1 (allLocal_vstar N))

/-- Theorem 5 in terms of `v_*`. -/
theorem le_vstar_of_pow {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) (h : (1 + v) ^ N ≤ 2) : v ≤ vstar N :=
  (allLocal_iff N h0 h1).1 (one_story_exists N v h0 h)

/-- Lemma 4(b) for the tilted pair, as used in Corollary 3. -/
theorem vstarAng_isGreatest (φ : ℝ) (N : ℕ) :
    IsGreatest {v | 0 ≤ v ∧ v ≤ 1 ∧ AllLocalG N (tilt φ v)} (vstarAng φ N) :=
  greatest_exists N _

/-- The `v ∈ [0,1]` in question are the interval `[0, v_*^φ(N)]`. -/
theorem allLocalG_tilt_iff (φ : ℝ) (N : ℕ) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    AllLocalG N (tilt φ v) ↔ v ≤ vstarAng φ N :=
  ⟨fun h => (vstarAng_isGreatest φ N).2 ⟨h0, h1, h⟩,
    fun h => allLocalG_mono _ h0 h (vstarAng_isGreatest φ N).1.2.2⟩

/-- `φ = π/2` is the pair `Z`, `v X`. -/
theorem vstarAng_pi_div_two (N : ℕ) : vstarAng (Real.pi / 2) N = vstar N := by
  simp [vstarAng, vstar_eq, tilt]

/-! ### Lemma 4(c) -/

/-- `ρ` at the last `N` places, and the first place in the state with answer `+1`. -/
def addOne (ρ : Matrix (Ans N) (Ans N) ℂ) : Matrix (Ans (N + 1)) (Ans (N + 1)) ℂ :=
  Matrix.of fun y y' => if y 0 = false ∧ y' 0 = false then ρ (Fin.tail y) (Fin.tail y') else 0

lemma sum_cons {M : Type*} [AddCommMonoid M] (f : Ans (N + 1) → M) :
    ∑ y, f y = ∑ w, f (Fin.cons true w) + ∑ w, f (Fin.cons false w) := by
  rw [← (Fin.consEquiv fun _ : Fin (N + 1) => Bool).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv]

lemma addOne_isState {ρ : Matrix (Ans N) (Ans N) ℂ} (h : IsState ρ) : IsState (addOne ρ) where
  psd := by
    let d : Ans (N + 1) → ℂ := fun y => if y 0 = false then 1 else 0
    have e : addOne ρ = Matrix.diagonal d * ρ.submatrix Fin.tail Fin.tail * (Matrix.diagonal d)ᴴ := by
      ext y y'
      rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h1 : y 0 = false <;> by_cases h2 : y' 0 = false <;> simp [addOne, d, h1, h2]
    rw [e]
    exact (h.psd.submatrix _).mul_mul_conjTranspose_same _
  trace_one := by
    rw [← h.trace_one]
    simp [Matrix.trace, sum_cons, addOne]

lemma put_succ (w : Ans N) (c : Ans (N + 1)) : put Fin.succ w c = Fin.cons (c 0) w := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [put, Fin.cons_zero]
    exact Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; exact Fin.succ_ne_zero a ha)
  · simp only [put, Fin.cons_succ]
    exact (Fin.succ_injective N).extend_apply _ _ _

lemma reduced_addOne (ρ : Matrix (Ans N) (Ans N) ℂ) : reduced Fin.succ (addOne ρ) = ρ := by
  ext w w'
  simp only [reduced, Matrix.of_apply, put_succ, sum_cons, addOne, Fin.cons_zero, Fin.cons_succ]
  have : ∀ c : Ans N, (∀ j, c j = false) ↔ c = fun _ => false := fun c =>
    ⟨fun h => funext h, fun h j => by rw [h]⟩
  simp [this]

/-- **Lemma 4(c), one value of `v`.** -/
theorem allLocal_of_succ {v : ℝ} (h : AllLocal (N + 1) v) : AllLocal N v := by
  intro ρ hρ
  obtain ⟨P, hP⟩ := h _ (addOne_isState hρ)
  have := (isStory_iff _ _ _).1 hP
  have h2 := this.marg (Fin.succ_injective N)
  rw [reduced_addOne] at h2
  exact ⟨_, (isStory_iff _ _ _).2 h2⟩

/-- **Lemma 4(c).** -/
theorem vstar_succ_le (N : ℕ) : vstar (N + 1) ≤ vstar N :=
  (allLocal_iff N (vstar_nonneg _) (vstar_le_one _)).1 (allLocal_of_succ (allLocal_vstar _))

theorem vstar_antitone : Antitone vstar := antitone_nat_of_succ_le vstar_succ_le

end OneStory
