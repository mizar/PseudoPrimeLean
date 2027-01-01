/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.GRH.EquivalentForms
public import PseudoPrime.PrimeTest
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGapClosure

/-!
# Refined Miller–Rabin criterion and executable BPSW tests

The library proves the prime-base criterion under GRH. The comparator solution supplies GRH
and uses the equivalence of the two formulations of the hypothesis. The BPSW tests and
their factor-detecting Selfridge search do not require GRH.
-/
