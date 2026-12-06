/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 136192 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step136192 : refinedDecayTerminal 1024 10168713438092 = 9672779431540 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step137216 : refinedDecayTerminal 1024 9672779431540 = 9201032411894 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step138240 : refinedDecayTerminal 1024 9201032411894 = 8752292765888 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step139264 : refinedDecayTerminal 1024 8752292765888 = 8325438410677 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join136192_2048 :
    refinedDecayTerminal 2048 10168713438092 = 9201032411894 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step136192, step137216]


/-- Compose the two verified terminal values. -/
private theorem join138240_2048 :
    refinedDecayTerminal 2048 9201032411894 = 8325438410677 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step138240, step139264]


/-- Compose the two verified terminal values. -/
private theorem join136192_4096 :
    refinedDecayTerminal 4096 10168713438092 = 8325438410677 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join136192_2048, join138240_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal136192 : refinedDecayTerminal 4096 10168713438092 = 8325438410677 :=
  join136192_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
