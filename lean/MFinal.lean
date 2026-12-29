import MAngle

/-! # Corollaries 2 and 3 with no hypothesis on `v_*`

The hypothesis `main` is supplied by Theorem 1, `tendsto_mul_vstar` in `onestory-large/LMain.lean`. -/

open Finset Matrix Filter Topology
open scoped ComplexOrder

namespace OneStory

/-- **Corollary 2, first part.** -/
theorem corollary2_limit :
    Tendsto (fun v : ℝ => v * (Nc v : ℝ)) (𝓝[>] 0) (𝓝 (Real.pi / 2)) :=
  parties_tendsto tendsto_mul_vstar

/-- **Corollary 2, second part.** -/
theorem corollary2_nonlocal {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1) :
    IsLeast {N : ℕ | ∃ ρ : Matrix (Ans N) (Ans N) ℂ, IsState ρ ∧ ¬ ∃ P, IsStory ρ v P} (Nc v) ∧
    2 ≤ Nc v ∧
    ∀ N : ℕ, Nc v ≤ N → ∃ ρ : Matrix (Ans N) (Ans N) ℂ, IsState ρ ∧ ¬ ∃ P, IsStory ρ v P :=
  nonlocal_from_Nc tendsto_mul_vstar h0 h1

/-- **Corollary 3.** -/
theorem corollary3 {φ : ℝ} (h0 : 0 < φ) (h1 : φ < Real.pi) :
    Tendsto (fun N : ℕ => (N : ℝ) * vstarAng φ N) atTop (𝓝 (Real.pi / (2 * Real.sin φ))) :=
  angle_tendsto tendsto_mul_vstar h0 h1

end OneStory
