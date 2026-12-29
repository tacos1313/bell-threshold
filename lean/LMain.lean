import LUpper
import LLocal

/-! # C and D: `N v_*(N) → π/2` (Theorem `thm:large`) -/

open Finset Filter Topology

namespace OneStory

/-- **C, the lower bound.** For every `τ < π/2` and all large `N`, every state of `N` places has a
story at `v = τ/N`. -/
theorem stories_of_large {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < Real.pi / 2) :
    ∃ N0 : ℕ, ∀ N ≥ N0, ∀ ρ : Matrix (Ans N) (Ans N) ℂ, IsState ρ → ∃ P, IsStory ρ (τ / N) P := by
  obtain ⟨N0, h⟩ := form_nonneg_of_large hτ hτ2
  exact ⟨N0, fun N hN ρ hρ => stories_of_form_nonneg (τ / N) (h N hN) ρ hρ⟩

/-- The values of `v` in `[0,1]` at which every state of `N` places has a story. -/
def safeSet (N : ℕ) : Set ℝ :=
  {v | 0 ≤ v ∧ v ≤ 1 ∧ ∀ ρ : Matrix (Ans N) (Ans N) ℂ, IsState ρ → ∃ P, IsStory ρ v P}

/-- `v_*(N)`. -/
noncomputable def vstar (N : ℕ) : ℝ := sSup (safeSet N)

lemma safeSet_bdd (N : ℕ) : BddAbove (safeSet N) := ⟨1, fun _ h => h.2.1⟩

lemma safeSet_zero (N : ℕ) : (0 : ℝ) ∈ safeSet N :=
  ⟨le_rfl, zero_le_one, fun ρ hρ => one_story_exists N 0 le_rfl (by simp) ρ hρ⟩

/-- Below `v_*(N)` every state has a story. -/
theorem story_below_vstar {N : ℕ} {v : ℝ} (h0 : 0 ≤ v) (h : v < vstar N)
    (ρ : Matrix (Ans N) (Ans N) ℂ) (hρ : IsState ρ) : ∃ P, IsStory ρ v P := by
  obtain ⟨w, hw, hvw⟩ := exists_lt_of_lt_csSup ⟨0, safeSet_zero N⟩ h
  exact hasStory_mono h0 hvw.le (hw.2.2 ρ hρ)

/-- **Theorem `thm:fail` for `v_*`.** `v_*(N) ≤ t_N`, with `t_N` as in equation `eq:line`. -/
theorem vstar_le {N : ℕ} (hN : 2 ≤ N) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / (2 * N))
    (he : Real.cos (N * θ) = ((2 * Real.cos θ) ^ N)⁻¹) : vstar N ≤ Real.tan θ := by
  refine csSup_le ⟨0, safeSet_zero N⟩ fun v hv => ?_
  by_contra hlt
  obtain ⟨ρ, hρ, hn⟩ := fail_above hN h0 h1 he (not_le.1 hlt)
  exact hn (hv.2.2 ρ hρ)

lemma vstar_le_tan {N : ℕ} (hN : 2 ≤ N) : vstar N ≤ Real.tan (Real.pi / (2 * N)) := by
  refine csSup_le ⟨0, safeSet_zero N⟩ fun v hv => ?_
  by_contra hlt
  obtain ⟨ρ, hρ, hn⟩ := fail_of_tan_le hN (not_le.1 hlt).le
  exact hn (hv.2.2 ρ hρ)

lemma tendsto_mul_tan : Tendsto (fun N : ℕ => (N : ℝ) * Real.tan (Real.pi / (2 * N))) atTop
    (𝓝 (Real.pi / 2)) := by
  have hd : HasDerivAt Real.tan 1 0 := by
    have := Real.hasDerivAt_tan (x := 0) (by simp)
    simpa using this
  have h1 := hd.tendsto_slope_zero_right
  simp only [zero_add, Real.tan_zero, sub_zero, smul_eq_mul] at h1
  have h2 : Tendsto (fun N : ℕ => Real.pi / (2 * (N : ℝ))) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_atTop.2 ⟨1, fun N hN => ?_⟩⟩
    · exact (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).const_div_atTop _
    · have : (0 : ℝ) < N := by exact_mod_cast hN
      exact Set.mem_Ioi.2 (div_pos Real.pi_pos (by linarith))
  have h3 := (h1.comp h2).const_mul (Real.pi / 2)
  rw [mul_one] at h3
  refine h3.congr' (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
  have : (0 : ℝ) < N := by exact_mod_cast hN
  have := Real.pi_pos
  simp only [Function.comp_apply]
  field_simp

/-- **D. Theorem `thm:large`: `N v_*(N) → π/2`.** -/
theorem tendsto_mul_vstar : Tendsto (fun N : ℕ => (N : ℝ) * vstar N) atTop (𝓝 (Real.pi / 2)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hpi := Real.pi_pos
    obtain ⟨τ, h1, h2⟩ := exists_between (max_lt ha (by positivity : (0 : ℝ) < Real.pi / 2))
    have hτ : 0 < τ := (le_max_right _ _).trans_lt h1
    obtain ⟨N0, h⟩ := stories_of_large hτ h2
    refine eventually_atTop.2 ⟨max N0 2, fun N hN => ?_⟩
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hmem : τ / N ∈ safeSet N := by
      refine ⟨by positivity, ?_, h N ((le_max_left _ _).trans hN)⟩
      rw [div_le_one hN0]
      linarith [Real.pi_le_four]
    have := le_csSup (safeSet_bdd N) hmem
    have h3 : τ ≤ N * vstar N := by
      rw [div_le_iff₀ hN0] at this
      rw [mul_comm]; exact this
    linarith [le_max_left a 0]
  · intro b hb
    have h1 := tendsto_mul_tan.eventually (gt_mem_nhds hb)
    filter_upwards [h1, eventually_ge_atTop 2] with N h2 hN
    refine lt_of_le_of_lt ?_ h2
    gcongr
    exact vstar_le_tan hN

end OneStory
