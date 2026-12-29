import UUpper
import ULocal
import LMain

/-! # Theorem 3 of the paper, its corollary for sequences, and the case of equal `v` -/

open Finset Filter Topology

namespace OneStoryU

open OneStory

/-! ### The theorem -/

/-- **Theorem 3(a) of the paper**, with `2 ≤ N` as an extra hypothesis. `hN` and the upper bound `v i ≤ 1`
are not needed: see `nonlocal_of_sum_arctan`. -/
theorem part_a {N : ℕ} (_hN : 2 ≤ N) (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (h : Real.pi / 2 ≤ ∑ i, Real.arctan (v i)) :
    ∃ ρ : Matrix (Ans N) (Ans N) ℂ, IsState ρ ∧ ¬ ∃ P, IsStoryV ρ v P :=
  nonlocal_of_sum_arctan v (fun i => (hv i).1) h

/-- **Theorem 3(b) of the paper.** -/
theorem part_b {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < Real.pi / 2) :
    ∃ η0 : ℝ, 0 < η0 ∧ ∀ (N : ℕ) (v : Fin N → ℝ), (∀ i, 0 ≤ v i ∧ v i ≤ η0) → ∑ i, v i ≤ τ →
      ∀ ρ : Matrix (Ans N) (Ans N) ℂ, IsState ρ → ∃ P, IsStoryV ρ v P := by
  obtain ⟨Q, hQ, h⟩ := formV_nonneg hτ hτ2
  exact ⟨Q⁻¹, inv_pos.2 hQ, fun N v hv hs ρ hρ =>
    storiesV_of_form_nonneg v (h N v (fun i => (hv i).1) (fun i => (hv i).2) hs) ρ hρ⟩

/-! ### The corollary for sequences -/

/-- The largest `v i` is small once the supremum tends to `0`. -/
lemma eventually_le_of_iSup {n : ℕ → ℕ} {v : ∀ j, Fin (n j) → ℝ}
    (hmax : Tendsto (fun j => ⨆ i, v j i) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ i, v j i ≤ ε := by
  filter_upwards [hmax.eventually (gt_mem_nhds hε)] with j hj i
  exact (le_ciSup (Set.finite_range (v j)).bddAbove i).trans hj.le

/-- `arctan v ≥ v / (1 + v)` for `v ≥ 0`. -/
lemma le_arctan {v : ℝ} (hv : 0 ≤ v) : v / (1 + v) ≤ Real.arctan v := by
  have h1 : Real.sin (Real.arctan v) ≤ Real.arctan v := Real.sin_le (Real.arctan_nonneg.2 hv)
  rw [Real.sin_arctan] at h1
  refine le_trans ?_ h1
  have h2 : √(1 + v ^ 2) ≤ 1 + v := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h3 : 0 < √(1 + v ^ 2) := Real.sqrt_pos.2 (by positivity)
  exact div_le_div_of_nonneg_left hv h3 h2

/-- **Corollary 4 of the paper, first half.** The upper limit is taken in the extended reals. -/
theorem eventually_local (n : ℕ → ℕ) (v : ∀ j, Fin (n j) → ℝ) (hv : ∀ j i, 0 ≤ v j i)
    (hmax : Tendsto (fun j => ⨆ i, v j i) atTop (𝓝 0))
    (hsum : limsup (fun j => ((∑ i, v j i : ℝ) : EReal)) atTop < ((Real.pi / 2 : ℝ) : EReal)) :
    ∀ᶠ j in atTop, ∀ ρ : Matrix (Ans (n j)) (Ans (n j)) ℂ, IsState ρ →
      ∃ P, IsStoryV ρ (v j) P := by
  have hpi := Real.pi_pos
  obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 hsum
  have ht2' : t < Real.pi / 2 := EReal.coe_lt_coe_iff.1 ht2
  obtain ⟨η0, hη, h⟩ := part_b (τ := max t (Real.pi / 4))
    (lt_of_lt_of_le (by positivity) (le_max_right _ _)) (max_lt ht2' (by linarith))
  filter_upwards [eventually_lt_of_limsup_lt ht1, eventually_le_of_iSup hmax hη] with j h1 h2
  exact h (n j) (v j) (fun i => ⟨hv j i, h2 i⟩)
    ((EReal.coe_lt_coe_iff.1 h1).le.trans (le_max_left _ _))

/-- **Corollary 4 of the paper, second half.** The lower limit is taken in the extended reals. -/
theorem eventually_nonlocal (n : ℕ → ℕ) (v : ∀ j, Fin (n j) → ℝ) (hv : ∀ j i, 0 ≤ v j i)
    (hmax : Tendsto (fun j => ⨆ i, v j i) atTop (𝓝 0))
    (hsum : ((Real.pi / 2 : ℝ) : EReal) < liminf (fun j => ((∑ i, v j i : ℝ) : EReal)) atTop) :
    ∀ᶠ j in atTop, ∃ ρ : Matrix (Ans (n j)) (Ans (n j)) ℂ, IsState ρ ∧
      ¬ ∃ P, IsStoryV ρ (v j) P := by
  have hpi := Real.pi_pos
  obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 hsum
  have ht1' : Real.pi / 2 < t := EReal.coe_lt_coe_iff.1 ht1
  have hr : 1 < t / (Real.pi / 2) := (one_lt_div (by positivity)).2 ht1'
  have hε : 0 < t / (Real.pi / 2) - 1 := by linarith
  filter_upwards [eventually_lt_of_lt_liminf ht2, eventually_le_of_iSup hmax hε] with j h1 h2
  refine nonlocal_of_sum_arctan (v j) (hv j) ?_
  have h3 : t ≤ ∑ i, v j i := (EReal.coe_lt_coe_iff.1 h1).le
  have ht0 : 0 < t := by linarith [half_pos hpi]
  calc Real.pi / 2 = t / (t / (Real.pi / 2)) := by field_simp
    _ ≤ (∑ i, v j i) / (t / (Real.pi / 2)) := by gcongr
    _ = ∑ i, v j i / (t / (Real.pi / 2)) := by rw [Finset.sum_div]
    _ ≤ ∑ i, Real.arctan (v j i) := by
        refine Finset.sum_le_sum fun i _ => le_trans ?_ (le_arctan (hv j i))
        have h4 := hv j i
        have h5 := h2 i
        exact div_le_div_of_nonneg_left h4 (by linarith) (by linarith)

/-! ### Equal `v` -/

/-- For equal `v` the theorem gives back `N v_*(N) → π/2`, with `vstar` the old definition. This proof
uses only the results of this folder, not `OneStory.tendsto_mul_vstar`. -/
theorem equal_case : Tendsto (fun N : ℕ => (N : ℝ) * vstar N) atTop (𝓝 (Real.pi / 2)) := by
  have hpi := Real.pi_pos
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨τ, h1, h2⟩ := exists_between (max_lt ha (by positivity : (0 : ℝ) < Real.pi / 2))
    have hτ : 0 < τ := (le_max_right _ _).trans_lt h1
    obtain ⟨η0, hη, h⟩ := part_b hτ h2
    have hsmall : ∀ᶠ N : ℕ in atTop, τ / N < η0 :=
      (tendsto_natCast_atTop_atTop.const_div_atTop τ).eventually (gt_mem_nhds hη)
    filter_upwards [hsmall, eventually_ge_atTop 2] with N h3 hN
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hmem : τ / N ∈ safeSet N := by
      refine ⟨by positivity, ?_, fun ρ hρ => ?_⟩
      · rw [div_le_one hN0]
        linarith [Real.pi_le_four]
      · obtain ⟨P, hP⟩ := h N (fun _ => τ / N) (fun _ => ⟨by positivity, h3.le⟩)
          (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [mul_div_cancel₀ _ hN0.ne']) ρ hρ
        exact ⟨P, (isStoryV_const ρ _ P).1 hP⟩
    have h4 := le_csSup (safeSet_bdd N) hmem
    have h5 : τ ≤ N * vstar N := by
      rw [div_le_iff₀ hN0] at h4
      rw [mul_comm]; exact h4
    linarith [le_max_left a 0]
  · intro b hb
    filter_upwards [tendsto_mul_tan.eventually (gt_mem_nhds hb), eventually_ge_atTop 2] with N h2 hN
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    refine lt_of_le_of_lt ?_ h2
    refine mul_le_mul_of_nonneg_left ?_ hN0.le
    refine csSup_le ⟨0, safeSet_zero N⟩ fun w hw => ?_
    by_contra hlt
    have hq : Real.pi / (2 * N) < Real.pi / 2 := by
      apply div_lt_div_of_pos_left hpi (by norm_num); linarith
    have hq0 : 0 < Real.pi / (2 * N) := by positivity
    have h3 : Real.pi / (2 * N) ≤ Real.arctan w := by
      rw [← Real.arctan_tan (x := Real.pi / (2 * N)) (by linarith) hq]
      exact Real.arctan_strictMono.monotone (not_le.1 hlt).le
    obtain ⟨ρ, hρ, hn⟩ := part_a hN (fun _ => w) (fun _ => ⟨hw.1, hw.2.1⟩) (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc Real.pi / 2 = N * (Real.pi / (2 * N)) := by field_simp
        _ ≤ N * Real.arctan w := by gcongr)
    obtain ⟨P, hP⟩ := hw.2.2 ρ hρ
    exact hn ⟨P, (isStoryV_const ρ _ P).2 hP⟩

end OneStoryU
