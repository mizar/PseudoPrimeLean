/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 287744 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step287744 : refinedDecayTerminal 1024 6215654177 = 5912513135 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step288768 : refinedDecayTerminal 510 5912513135 = 5767095838 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join287744_1534 :
    refinedDecayTerminal 1534 6215654177 = 5767095838 := by
  rw [show (1534 : ℕ) = 1024 + 510 by decide,
    refined_decay_terminal_append, step287744, step288768]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal287744 : refinedDecayTerminal 1534 6215654177 = 5767095838 :=
  join287744_1534

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
