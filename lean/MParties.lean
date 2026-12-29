import MStar

/-! # Corollary 2: the least number of parties

Theorem 1, `N v_*(N) → π/2`, is an explicit hypothesis (`main`). -/

open Finset Matrix Filter Topology
open scoped ComplexOrder

namespace OneStory

/-- `¬ AllLocal N v` says that some state is nonlocal. -/
lemma not_allLocal (N : ℕ) (v : ℝ) : ¬ AllLocal N v ↔
    ∃ ρ : Matrix (Ans N) (Ans N) ℂ, IsState ρ ∧ ¬ ∃ P, IsStory ρ v P := by
  simp only [AllLocal, not_forall, exists_prop]

/-- One more place does not remove nonlocality. No hypothesis on `v_*`. -/
theorem nonlocal_of_le {v : ℝ} {M N : ℕ} (hMN : M ≤ N) (h : ¬ AllLocal M v) : ¬ AllLocal N v := by
  induction hMN with
  | refl => exact h
  | step _ ih => exact fun hN => ih (allLocal_of_succ hN)

/-- `v_*(1) = 1`. -/
theorem vstar_one : vstar 1 = 1 :=
  le_antisymm (vstar_le_one 1) (le_vstar_of_pow zero_le_one le_rfl (by norm_num))

lemma vstar_tendsto_zero (main : Tendsto (fun N : ℕ => (N : ℝ) * vstar N) atTop (𝓝 (Real.pi / 2))) :
    Tendsto vstar atTop (𝓝 0) := by
  have h := main.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

lemma exists_nonlocal (main : Tendsto (fun N : ℕ => (N : ℝ) * vstar N) atTop (𝓝 (Real.pi / 2)))
    {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1) : ∃ N, ¬ AllLocal N v := by
  obtain ⟨N, hN⟩ := ((vstar_tendsto_zero main).eventually_lt_const h0).exists
  exact ⟨N, fun h => absurd ((allLocal_iff N h0.le h1).1 h) (not_le.2 hN)⟩

/-- **Corollary 2, second part.** `N_c(v)` is the least number of places at which some state is
nonlocal, it is at least `2`, and for every `N ≥ N_c(v)` some state of `N` places is nonlocal. -/
theorem nonlocal_from_Nc
    (main : Tendsto (fun N : ℕ => (N : ℝ) * vstar N) atTop (𝓝 (Real.pi / 2)))
    {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1) :
    IsLeast {N : ℕ | ∃ ρ : Matrix (Ans N) (Ans N) ℂ, IsState ρ ∧ ¬ ∃ P, IsStory ρ v P} (Nc v) ∧
    2 ≤ Nc v ∧
    ∀ N : ℕ, Nc v ≤ N → ∃ ρ : Matrix (Ans N) (Ans N) ℂ, IsState ρ ∧ ¬ ∃ P, IsStory ρ v P := by
  have hne : {N | ¬ AllLocal N v}.Nonempty := exists_nonlocal main h0 h1
  have hm : ¬ AllLocal (Nc v) v := Nat.sInf_mem hne
  refine ⟨⟨(not_allLocal _ _).1 hm, fun N hN => Nat.sInf_le ((not_allLocal N v).2 hN)⟩, ?_,
    fun N hN => (not_allLocal _ _).1 (nonlocal_of_le hN hm)⟩
  by_contra hlt
  have h2 : ¬ AllLocal 1 v := nonlocal_of_le (by omega) hm
  exact h2 ((allLocal_iff 1 h0.le h1).2 (by rw [vstar_one]; exact h1))

/-- `v_*(N_c) < v ≤ v_*(N_c - 1)`. -/
lemma Nc_between
    (main : Tendsto (fun N : ℕ => (N : ℝ) * vstar N) atTop (𝓝 (Real.pi / 2)))
    {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1) : vstar (Nc v) < v ∧ v ≤ vstar (Nc v - 1) := by
  have hne : {N | ¬ AllLocal N v}.Nonempty := exists_nonlocal main h0 h1
  have hm : ¬ AllLocal (Nc v) v := Nat.sInf_mem hne
  have h2 := (nonlocal_from_Nc main h0 h1).2.1
  refine ⟨not_le.1 fun h => hm ((allLocal_iff _ h0.le h1).2 h), (allLocal_iff _ h0.le h1).1 ?_⟩
  by_contra h
  have : Nc v ≤ Nc v - 1 := Nat.sInf_le h
  omega

lemma Nc_tendsto
    (main : Tendsto (fun N : ℕ => (N : ℝ) * vstar N) atTop (𝓝 (Real.pi / 2))) :
    Tendsto Nc (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have hc : ContinuousAt (fun v : ℝ => (1 + v) ^ M) 0 := by fun_prop
  have h2 : ∀ᶠ v : ℝ in 𝓝 0, (1 + v) ^ M < 2 := by
    refine hc.eventually_lt_const ?_
    norm_num
  have h1 : ∀ᶠ v : ℝ in 𝓝 0, v < 1 := eventually_lt_nhds zero_lt_one
  filter_upwards [self_mem_nhdsWithin, h2.filter_mono nhdsWithin_le_nhds,
    h1.filter_mono nhdsWithin_le_nhds] with v h0 hv hv1
  have h0' : (0 : ℝ) < v := h0
  by_contra hlt
  have hne : {N | ¬ AllLocal N v}.Nonempty := exists_nonlocal main h0' hv1.le
  have hm : ¬ AllLocal (Nc v) v := Nat.sInf_mem hne
  exact nonlocal_of_le (not_le.1 hlt).le hm (one_story_exists M v h0'.le hv.le)

/-- **Corollary 2, first part.** `v N_c(v) → π/2` as `v → 0` from above. -/
theorem parties_tendsto
    (main : Tendsto (fun N : ℕ => (N : ℝ) * vstar N) atTop (𝓝 (Real.pi / 2))) :
    Tendsto (fun v : ℝ => v * (Nc v : ℝ)) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  have hN := Nc_tendsto main
  have lo : Tendsto (fun v : ℝ => (Nc v : ℝ) * vstar (Nc v)) (𝓝[>] 0) (𝓝 (Real.pi / 2)) :=
    main.comp hN
  have g : Tendsto (fun N : ℕ => (N : ℝ) * vstar (N - 1)) atTop (𝓝 (Real.pi / 2)) := by
    have h := (main.add (vstar_tendsto_zero main)).comp (tendsto_sub_atTop_nat 1)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp only [Function.comp, Nat.cast_sub hN, Nat.cast_one]
    ring
  have hi : Tendsto (fun v : ℝ => (Nc v : ℝ) * vstar (Nc v - 1)) (𝓝[>] 0) (𝓝 (Real.pi / 2)) :=
    g.comp hN
  have h1 : ∀ᶠ v : ℝ in 𝓝[>] 0, v < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, h1] with v h0 hv
    rw [mul_comm v]
    exact mul_le_mul_of_nonneg_left (Nc_between main h0 hv.le).1.le (Nat.cast_nonneg _)
  · filter_upwards [self_mem_nhdsWithin, h1] with v h0 hv
    rw [mul_comm v]
    exact mul_le_mul_of_nonneg_left (Nc_between main h0 hv.le).2 (Nat.cast_nonneg _)

end OneStory
