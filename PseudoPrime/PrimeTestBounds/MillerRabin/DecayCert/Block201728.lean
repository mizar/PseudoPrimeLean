/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 201728 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step201728 : refinedDecayTerminal 1024 414499171077 = 394283807948 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step202752 : refinedDecayTerminal 1024 394283807948 = 375054359737 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step203776 : refinedDecayTerminal 1024 375054359737 = 356762742771 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step204800 : refinedDecayTerminal 1024 356762742771 = 339363218489 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join201728_2048 :
    refinedDecayTerminal 2048 414499171077 = 375054359737 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step201728, step202752]


/-- Compose the two verified terminal values. -/
private theorem join203776_2048 :
    refinedDecayTerminal 2048 375054359737 = 339363218489 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step203776, step204800]


/-- Compose the two verified terminal values. -/
private theorem join201728_4096 :
    refinedDecayTerminal 4096 414499171077 = 339363218489 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join201728_2048, join203776_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal201728 : refinedDecayTerminal 4096 414499171077 = 339363218489 :=
  join201728_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
