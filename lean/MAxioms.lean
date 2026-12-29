import MFinal
import MTree

/-! Statements and axioms of the main theorems. -/

open OneStory

#print safeSet
#print vstar
#print Nc
#print vstarAng

-- Lemma 4(b),(c)
#check @vstar_isGreatest
#print axioms vstar_isGreatest
#check @allLocal_iff
#print axioms allLocal_iff
#check @vstar_succ_le
#print axioms vstar_succ_le
#check @vstarAng_isGreatest
#print axioms vstarAng_isGreatest

-- Corollary 2 (Theorem 1 is the hypothesis `main`)
#check @parties_tendsto
#print axioms parties_tendsto
#check @nonlocal_from_Nc
#print axioms nonlocal_from_Nc

-- Corollary 3 (Theorem 1 is the hypothesis `main` of the last one only)
#check @angle_lower
#print axioms angle_lower
#check @angle_upper
#print axioms angle_upper
#check @angle_tendsto
#print axioms angle_tendsto

-- Corollaries 2 and 3 with Theorem 1 supplied
#check @corollary2_limit
#print axioms corollary2_limit
#check @corollary2_nonlocal
#print axioms corollary2_nonlocal
#check @corollary3
#print axioms corollary3

-- Proposition 11
#check @reduced_isState
#print axioms reduced_isState
#check @tree_story
#print axioms tree_story
