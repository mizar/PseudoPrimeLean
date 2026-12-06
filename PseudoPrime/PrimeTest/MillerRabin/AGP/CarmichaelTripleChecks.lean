/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.LeastPassingCarmichael
import PseudoPrime.PrimeTest.MillerRabin.AGP.CarmichaelMiddleBranches
import Mathlib.Tactic.NormNum.Prime

/-! # Five-base check for the Carmichael branch at 239 -/

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- The branch at 239 passes the five-base check by the checked middle-range scan. -/
public theorem check_carmichael_branch_239 :
    checkCarmichaelBranch {6, 10, 15, 47, 83} 3215031751 239 = true := by
  have hp : 239 ∈ Nat.primesLE (Nat.sqrt 3215031751) :=
    Nat.mem_primesLE.mpr ⟨Nat.le_sqrt'.mpr (by decide), by norm_num only⟩
  exact check_carmichael_middle_branch (by decide) (by decide) hp

end PseudoPrime.PrimeTest.MillerRabin.AGP
