/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.FiniteBases
import PseudoPrime.PrimeTest.MillerRabin.AGP.InitialBasesConstruction
import PseudoPrime.AnalyticNumberTheory.AGP.UnconditionalProgressionCountData

/-! # Unconditional unboundedness for initial Miller–Rabin bases -/

@[expose] public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/--
Assumptions: none beyond the standard foundations; no GRH or analytic supply
hypothesis is required.

Claim: for every pair of natural bounds `B` and `C`, there exists a Carmichael
number greater than `C` that passes the strong Miller-Rabin test at every
positive base at most `B`.

Content: for each fixed initial segment of positive bases, such Carmichael
numbers are arbitrarily large.

Proof: apply the progression-count-data-to-initial-bases construction to the
unconditional progression-count theorem. The existing construction converts
these data to prime supply and then to a finite Carmichael product.

Role: expose `AGPInitialBasesUnbounded` unconditionally, so callers need not
provide progression-count data or a prime-supply hypothesis.
-/
theorem agp_initial_bases_unbounded : AGPInitialBasesUnbounded :=
  initialBasesUnbounded_of_countData
    AnalyticNumberTheory.AGP.agp_progression_count_data_exists_unconditional

end PseudoPrime.PrimeTest.MillerRabin.AGP
