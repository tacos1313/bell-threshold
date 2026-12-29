import ULimit
import LBump

/-! # Localisation (Step 1 of the paper), and the lower bound for every score -/

open Finset Filter Topology

namespace OneStoryU

open OneStory

variable {N : ℕ} {v : Fin N → ℝ} {f : Ans N → Ans N → ℝ} {ψ : Ans N → ℝ}

lemma sum_prod_sets (v : Fin N → ℝ) : ∑ S : Finset (Fin N), ∏ i ∈ S, v i = ∏ i, (1 + v i) := by
  have h : ∏ i, (v i + 1) = ∑ S ∈ (univ : Finset (Fin N)).powerset,
      (∏ i ∈ S, v i) * ∏ i ∈ univ \ S, (1 : ℝ) := Finset.prod_add v (fun _ => 1) univ
  simp only [Finset.prod_const_one, mul_one, Finset.powerset_univ] at h
  rw [← h]
  exact Finset.prod_congr rfl fun i _ => add_comm _ _

lemma prod_one_add_le {τ : ℝ} (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i ≤ τ) :
    ∏ i, (1 + v i) ≤ Real.exp τ := by
  calc ∏ i, (1 + v i) ≤ ∏ i, Real.exp (v i) :=
        Finset.prod_le_prod₀ (fun i _ => by linarith [hv i])
          (fun i _ => by linarith [Real.add_one_le_exp (v i)])
    _ = Real.exp (∑ i, v i) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp τ := Real.exp_le_exp.2 hs

lemma sum_phi_le (hv : ∀ i, 0 ≤ v i) (f : Ans N → Ans N → ℝ) (ψ : Ans N → ℝ) :
    ∑ z, ∑ S : Finset (Fin N), (∏ i ∈ S, v i) * (phi f ψ z * phi f ψ (flip z S)) ≤
      (∏ i, (1 + v i)) * ∑ z, phi f ψ z ^ 2 := by
  rw [Finset.sum_comm, ← sum_prod_sets, Finset.sum_mul]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => hv i)
  have e := sum_comp_flip S fun z => phi f ψ z ^ 2
  have : ∑ z, phi f ψ z * phi f ψ (flip z S) ≤
      ∑ z, (phi f ψ z ^ 2 + phi f ψ (flip z S) ^ 2) / 2 :=
    Finset.sum_le_sum fun z _ => by nlinarith [sq_nonneg (phi f ψ z - phi f ψ (flip z S))]
  rw [← Finset.sum_div, Finset.sum_add_distrib, e] at this
  linarith

/-- **Localisation.** Cutting `ψ` with the bumps on the axis `c log a` costs little. -/
lemma localise {c : ℝ} (hv : ∀ i, 0 ≤ v i) (hf : IsScore f) (hpos : ∀ z, 0 < coef f ∅ z)
    (B : Finset ℤ) (hB : ∀ z, ⌊c * Real.log (coef f ∅ z)⌋ ∈ B ∧ ⌊c * Real.log (coef f ∅ z)⌋ + 1 ∈ B) :
    ∑ b ∈ B, formV v f (fun z => bump (c * Real.log (coef f ∅ z) - b) * ψ z) -
      4 * Real.pi ^ 2 * c ^ 2 * ((∏ i, (1 + v i)) * ∑ z, phi f ψ z ^ 2) ≤ formV v f ψ := by
  set u : Ans N → ℝ := fun z => c * Real.log (coef f ∅ z) with hu
  set D : Ans N → Ans N → ℝ := fun z z' => ∑ b ∈ B, (bump (u z - b) - bump (u z' - b)) ^ 2 with hD
  have hone : ∀ z, ∑ b ∈ B, bump (u z - b) ^ 2 = 1 := fun z => bump_sq_sum B (hB z).1 (hB z).2
  have hprod : ∀ z z', ∑ b ∈ B, bump (u z - b) * bump (u z' - b) = 1 - D z z' / 2 := by
    intro z z'
    have : D z z' = ∑ b ∈ B, bump (u z - b) ^ 2 + ∑ b ∈ B, bump (u z' - b) ^ 2 -
        2 * ∑ b ∈ B, bump (u z - b) * bump (u z' - b) := by
      rw [hD, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hone, hone] at this
    linarith
  have h1 : ∑ b ∈ B, formV v f (fun z => bump (u z - b) * ψ z) =
      formV v f ψ - ∑ z, ∑ S : Finset (Fin N),
        (∏ i ∈ S, v i) * coef f S z * (ψ z * ψ (flip z S)) * (D z (flip z S) / 2) := by
    unfold formV
    rw [← Finset.sum_sub_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    have : ∑ b ∈ B, (∏ i ∈ S, v i) * coef f S z *
        (bump (u z - b) * ψ z * (bump (u (flip z S) - b) * ψ (flip z S))) =
          (∏ i ∈ S, v i) * coef f S z * (ψ z * ψ (flip z S)) *
          ∑ b ∈ B, bump (u z - b) * bump (u (flip z S) - b) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [this, hprod]; ring
  have h2 : |∑ z, ∑ S : Finset (Fin N),
        (∏ i ∈ S, v i) * coef f S z * (ψ z * ψ (flip z S)) * (D z (flip z S) / 2)| ≤
      4 * Real.pi ^ 2 * c ^ 2 * ∑ z, ∑ S : Finset (Fin N),
        (∏ i ∈ S, v i) * (phi f ψ z * phi f ψ (flip z S)) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
    have hvS : 0 ≤ ∏ i ∈ S, v i := Finset.prod_nonneg fun i _ => hv i
    have hD0 : 0 ≤ D z (flip z S) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hD1 : D z (flip z S) ≤ Real.pi ^ 2 * (u z - u (flip z S)) ^ 2 := bump_diff_sum B _ _
    have hs : ∀ z, Real.exp (Real.log (coef f ∅ z) / 2) = √(coef f ∅ z) := by
      intro z
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hpos z)]
      congr 1; ring
    have hk := min_exp_sq (Real.log (coef f ∅ z)) (Real.log (coef f ∅ (flip z S))) |coef f S z|
      (by rw [Real.exp_log (hpos z)]; exact abs_coef_le hf.nonneg S z)
      (by rw [Real.exp_log (hpos _), ← hf.symm]; exact abs_coef_le hf.nonneg S _)
    rw [hs, hs] at hk
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hvS,
      abs_of_nonneg (by linarith : 0 ≤ D z (flip z S) / 2)]
    have h3 : |coef f S z| * D z (flip z S) ≤
        Real.pi ^ 2 * c ^ 2 * (8 * (√(coef f ∅ z) * √(coef f ∅ (flip z S)))) := by
      calc |coef f S z| * D z (flip z S)
          ≤ |coef f S z| * (Real.pi ^ 2 * (u z - u (flip z S)) ^ 2) := by gcongr
        _ = Real.pi ^ 2 * c ^ 2 * (|coef f S z| *
            (Real.log (coef f ∅ z) - Real.log (coef f ∅ (flip z S))) ^ 2) := by
            simp only [hu]; ring
        _ ≤ _ := by gcongr
    have h4 := mul_le_mul_of_nonneg_left h3
      (by positivity : 0 ≤ (∏ i ∈ S, v i) * (|ψ z| * |ψ (flip z S)|) / 2)
    unfold phi
    calc (∏ i ∈ S, v i) * |coef f S z| * (|ψ z| * |ψ (flip z S)|) * (D z (flip z S) / 2)
        = (∏ i ∈ S, v i) * (|ψ z| * |ψ (flip z S)|) / 2 * (|coef f S z| * D z (flip z S)) := by ring
      _ ≤ _ := h4
      _ = _ := by ring
  have h3 := (abs_le.1 (h2.trans (mul_le_mul_of_nonneg_left (sum_phi_le hv f ψ)
    (by positivity)))).1
  rw [h1]
  linarith

/-- **Every score has a nonnegative form, once all `v i` are small and `∑ v i ≤ τ < π/2`.** -/
theorem formV_nonneg {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < Real.pi / 2) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ (N : ℕ) (v : Fin N → ℝ), (∀ i, 0 ≤ v i) → (∀ i, v i ≤ Q⁻¹) →
      ∑ i, v i ≤ τ → ∀ f : Ans N → Ans N → ℝ, IsScore f → ∀ ψ, 0 ≤ formV v f ψ := by
  obtain ⟨R, hR, hR2⟩ := exists_between hτ2
  obtain ⟨Q0, hQ0, h0⟩ := local_lower_scaled hτ hR hR2
  set ε := Real.exp (-R) * Real.cos R / 2 with hε
  have hcos : 0 < Real.cos R := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hR2⟩
  have hε0 : 0 < ε := by positivity
  -- the error of the localisation tends to zero
  have hlim : Tendsto (fun Q : ℝ => 4 * Real.pi ^ 2 * (4 / Real.log Q) ^ 2 * Real.exp τ) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun Q : ℝ => 4 / Real.log Q) atTop (𝓝 0) :=
      Real.tendsto_log_atTop.const_div_atTop 4
    have h2 := ((h1.pow 2).const_mul (4 * Real.pi ^ 2)).mul_const (Real.exp τ)
    simpa using h2
  obtain ⟨Q1, h1⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε0))
  set Q : ℝ := max (max Q0 Q1) 2 with hQdef
  have hQa : Q0 ≤ Q := (le_max_left _ _).trans (le_max_left _ _)
  have hQb : Q1 ≤ Q := (le_max_right _ _).trans (le_max_left _ _)
  have hQ2 : 2 ≤ Q := le_max_right _ _
  have hQp : 0 < Q := by linarith
  have hlog : 0 < Real.log Q := Real.log_pos (by linarith)
  refine ⟨Q, hQp, fun N v hv hv1 hv2 f hf ψ => ?_⟩
  -- first for positive weights
  have main : ∀ f : Ans N → Ans N → ℝ, IsScore f → (∀ z, 0 < coef f ∅ z) →
      0 ≤ formV v f ψ := by
    intro f hf hpos
    set c : ℝ := 4 / Real.log Q with hc
    have hc0 : 0 < c := by positivity
    set u : Ans N → ℝ := fun z => c * Real.log (coef f ∅ z) with hu
    set B : Finset ℤ := univ.biUnion fun z : Ans N => {⌊u z⌋, ⌊u z⌋ + 1} with hB
    have hBm : ∀ z, ⌊u z⌋ ∈ B ∧ ⌊u z⌋ + 1 ∈ B := fun z =>
      ⟨Finset.mem_biUnion.2 ⟨z, mem_univ z, by simp⟩, Finset.mem_biUnion.2 ⟨z, mem_univ z, by simp⟩⟩
    have hl := localise (ψ := ψ) hv hf hpos B hBm
    have hsum : ∑ z, phi f ψ z ^ 2 = ∑ z, coef f ∅ z * ψ z ^ 2 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [phi, mul_pow, Real.sq_sqrt (hpos z).le, sq_abs]
    set S := ∑ z, coef f ∅ z * ψ z ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun z _ => mul_nonneg (hpos z).le (sq_nonneg _)
    have hblock : ∀ b ∈ B, ε * ∑ z, coef f ∅ z * (bump (u z - b) * ψ z) ^ 2 ≤
        formV v f (fun z => bump (u z - b) * ψ z) := by
      intro b _
      refine h0 Q hQa N v hv hv1 hv2 f _ (Real.exp ((b - 1) / c)) (Real.exp_pos _) hf fun z hz => ?_
      have h2 := abs_lt.1 (abs_lt_of_bump (left_ne_zero_of_mul hz))
      have h3 : (b - 1) / c ≤ Real.log (coef f ∅ z) := by
        rw [div_le_iff₀ hc0, mul_comm]; simp only [hu] at h2; linarith
      have h4 : Real.log (coef f ∅ z) ≤ (b + 1) / c := by
        rw [le_div_iff₀ hc0, mul_comm]; simp only [hu] at h2; linarith
      constructor
      · rw [← Real.exp_log (hpos z)]; exact Real.exp_le_exp.2 h3
      · have h5 : Real.exp ((b - 1) / c) * √Q = Real.exp ((b + 1) / c) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQp, ← Real.exp_add]
          congr 1
          rw [hc]; field_simp; ring
        rw [h5]
        calc coef f ∅ z = Real.exp (Real.log (coef f ∅ z)) := (Real.exp_log (hpos z)).symm
          _ ≤ _ := Real.exp_le_exp.2 h4
    have hblocks := Finset.sum_le_sum hblock
    have hmass : ∑ b ∈ B, ε * ∑ z, coef f ∅ z * (bump (u z - b) * ψ z) ^ 2 = ε * S := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      have : ∀ b : ℤ, coef f ∅ z * (bump (u z - b) * ψ z) ^ 2 =
          coef f ∅ z * ψ z ^ 2 * bump (u z - b) ^ 2 := fun b => by ring
      simp only [this]
      rw [← Finset.mul_sum, bump_sq_sum B (hBm z).1 (hBm z).2, mul_one]
    rw [hmass] at hblocks
    have hexp : ∏ i, (1 + v i) ≤ Real.exp τ := prod_one_add_le hv hv2
    have herr : 4 * Real.pi ^ 2 * c ^ 2 * ((∏ i, (1 + v i)) * ∑ z, phi f ψ z ^ 2) ≤ ε * S := by
      rw [hsum]
      calc 4 * Real.pi ^ 2 * c ^ 2 * ((∏ i, (1 + v i)) * S)
          ≤ 4 * Real.pi ^ 2 * c ^ 2 * (Real.exp τ * S) := by gcongr
        _ = (4 * Real.pi ^ 2 * c ^ 2 * Real.exp τ) * S := by ring
        _ ≤ ε * S := by
            gcongr
            exact (h1 Q hQb).le
    linarith
  -- then add a small constant
  have hadd : ∀ δ : ℝ, 0 < δ → 0 ≤ formV v f ψ + δ * ∑ z, ψ z ^ 2 := by
    intro δ hδ
    have hco : ∀ (S : Finset (Fin N)) z, coef (fun z x => f z x + δ) S z =
        coef f S z + δ * if S = ∅ then 1 else 0 := by
      intro S z
      have h2 : (1 / 2 : ℝ) ^ N * ∑ x : Ans N, ∏ i ∈ S, sgn (x i) = if S = ∅ then 1 else 0 := by
        rw [Finset.mul_sum]
        simp only [chi_eq]
        rw [sum_prod_place (fun i b => if i ∈ S then sgn b / 2 else 1 / 2)]
        split_ifs with hS
        · subst hS
          rw [Finset.prod_eq_one]
          intro i _; norm_num
        · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
          rw [Finset.prod_eq_zero (mem_univ i)]
          simp only [hi, sgn, ite_true]; norm_num
      rw [← h2]
      simp only [coef, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hsc : IsScore fun z x => f z x + δ :=
      ⟨fun z x => by linarith [hf.nonneg z x], fun S T z hT => by
        rw [hco, hco, hf.indep _ _ _ hT]⟩
    have h2 := main _ hsc fun z => by
      rw [hco]; have := coef_empty_nonneg hf.nonneg z; simp; linarith
    have h3 : formV v (fun z x => f z x + δ) ψ = formV v f ψ + δ * ∑ z, ψ z ^ 2 := by
      unfold formV
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [hco, mul_add, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single ∅]
      · simp only [Finset.prod_empty, one_mul, ite_true, mul_one, flip_empty]; ring
      · intro S _ hS; simp [hS]
      · simp
    rwa [h3] at h2
  by_contra hneg
  push Not at hneg
  have hq : 0 ≤ ∑ z, ψ z ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
  have := hadd (-formV v f ψ / (2 * (∑ z, ψ z ^ 2 + 1))) (by
    apply div_pos (by linarith) (by linarith))
  have h5 : -formV v f ψ / (2 * (∑ z, ψ z ^ 2 + 1)) * ∑ z, ψ z ^ 2 ≤ -formV v f ψ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  linarith

end OneStoryU
