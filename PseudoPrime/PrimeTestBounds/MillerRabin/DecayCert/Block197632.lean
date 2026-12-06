/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 197632 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step197632 : refinedDecayTerminal 1024 506270430830 = 481579330564 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step198656 : refinedDecayTerminal 1024 481579330564 = 458092429465 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step199680 : refinedDecayTerminal 1024 458092429465 = 435750998038 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step200704 : refinedDecayTerminal 1024 435750998038 = 414499171077 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join197632_2048 :
    refinedDecayTerminal 2048 506270430830 = 458092429465 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step197632, step198656]


/-- Compose the two verified terminal values. -/
private theorem join199680_2048 :
    refinedDecayTerminal 2048 458092429465 = 414499171077 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step199680, step200704]


/-- Compose the two verified terminal values. -/
private theorem join197632_4096 :
    refinedDecayTerminal 4096 506270430830 = 414499171077 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join197632_2048, join199680_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal197632 : refinedDecayTerminal 4096 506270430830 = 414499171077 :=
  join197632_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
