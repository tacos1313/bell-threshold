import SDefs

open Finset Matrix
open scoped ComplexOrder

namespace OneStory

variable {N : ℕ}

/-! ### Flips -/

lemma flip_flip (z : Ans N) (S : Finset (Fin N)) : flip (flip z S) S = z := by
  funext i; by_cases h : i ∈ S <;> simp [flip, h]

lemma flip_empty (z : Ans N) : flip z ∅ = z := by funext i; simp [flip]

/-- Summing over all second labels is summing over all sets of flipped places. -/
lemma sum_flip {M : Type*} [AddCommMonoid M] (y : Ans N) (f : Ans N → M) :
    ∑ y', f y' = ∑ T : Finset (Fin N), f (flip y T) := by
  symm
  refine Finset.sum_bij' (fun T _ => flip y T) (fun y' _ => univ.filter fun i => y i ≠ y' i)
    (by simp) (by simp) ?_ ?_ (by simp)
  · intro T _
    ext i
    by_cases h : i ∈ T <;> simp [flip, h]
  · intro y' _
    funext i
    by_cases h : y i = y' i
    · simp [flip, h]
    · simp only [flip, mem_filter, mem_univ, true_and, ne_eq, h, not_false_eq_true, ite_true]
      cases hy : y i <;> cases hy' : y' i <;> simp_all

lemma sum_comp_flip {M : Type*} [AddCommMonoid M] (T : Finset (Fin N)) (f : Ans N → M) :
    ∑ z, f (flip z T) = ∑ z, f z :=
  Finset.sum_bij' (fun z _ => flip z T) (fun z _ => flip z T) (by simp) (by simp)
    (by simp [flip_flip]) (by simp [flip_flip]) (by simp)

/-! ### Entries of the one-place effects -/

lemma askZ_apply (b c d : Bool) : askZ b c d = if c = b ∧ d = b then 1 else 0 := by
  cases b <;> cases c <;> cases d <;> simp [askZ, pauliZ, sgn] <;> norm_num

lemma askX_apply (v : ℝ) (b c d : Bool) :
    askX v b c d = if c = d then 1 / 2 else (v : ℂ) * (sgn b : ℂ) / 2 := by
  cases b <;> cases c <;> cases d <;> simp [askX, pauliX, sgn] <;> ring

/-! ### What positivity gives -/

lemma pz_nonneg {ρ : Matrix (Ans N) (Ans N) ℂ} (h : ρ.PosSemidef) (z : Ans N) : 0 ≤ pz ρ z := by
  have := h.diag_nonneg (i := z)
  exact (Complex.le_def.1 this).1

lemma entry_conj {ρ : Matrix (Ans N) (Ans N) ℂ} (h : ρ.PosSemidef) (y z : Ans N) :
    ρ y z = star (ρ z y) := (h.1.apply y z).symm

lemma pz_cast {ρ : Matrix (Ans N) (Ans N) ℂ} (h : ρ.PosSemidef) (z : Ans N) :
    (pz ρ z : ℂ) = ρ z z := by
  have := h.diag_nonneg (i := z)
  apply Complex.ext
  · simp [pz]
  · simpa using (Complex.le_def.1 this).2

/-- `|2 Re ρ(y,z)| ≤ p(y) + p(z)`. -/
lemma two_re_le {ρ : Matrix (Ans N) (Ans N) ℂ} (h : ρ.PosSemidef) (y z : Ans N) :
    |2 * (ρ y z).re| ≤ pz ρ y + pz ρ z := by
  have hre : (ρ z y).re = (ρ y z).re := by rw [entry_conj h z y]; simp
  have hp := (Complex.le_def.1
    (h.dotProduct_mulVec_nonneg (Pi.single y (1 : ℂ) + Pi.single z (1 : ℂ)))).1
  have hm := (Complex.le_def.1
    (h.dotProduct_mulVec_nonneg (Pi.single y (1 : ℂ) - Pi.single z (1 : ℂ)))).1
  simp [Matrix.mulVec_add, add_dotProduct, dotProduct_add, ← Pi.single_star] at hp
  simp [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, ← Pi.single_star] at hm
  unfold pz
  rw [abs_le]
  constructor <;> linarith

end OneStory
