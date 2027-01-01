/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.Lucas.Defs

/-!
# Lucas parameters

This structure keeps the discriminant equation available to proofs while the
executable Lucas APIs continue to accept explicit integer parameters.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest

/--
Signed Lucas recurrence parameters equipped with the discriminant invariant.
`P` and `Q` define the `U` and `V` recurrences, `D` names their discriminant, and `discr` proves
`D = P * P - 4 * Q`. No Jacobi, coprimality, or modulus-primality property is stored.
The record keeps the discriminant equation available when passing parameters from Selfridge
selection to propositional Lucas criteria and sequence projections.
-/
structure LucasParams where
  /-- The discriminant of the Lucas parameter pair. -/
  D : ℤ
  /-- The first recurrence parameter. -/
  P : ℤ
  /-- The second recurrence parameter. -/
  Q : ℤ
  /-- The discriminant equation relating `D`, `P`, and `Q`. -/
  discr : D = P * P - 4 * Q

end PseudoPrime.PrimeTest
