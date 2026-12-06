/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 152576 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step152576 : refinedDecayTerminal 1024 4569097474785 = 4346259961385 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step153600 : refinedDecayTerminal 1024 4346259961385 = 4134290361753 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step154624 : refinedDecayTerminal 1024 4134290361753 = 3932658641488 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step155648 : refinedDecayTerminal 1024 3932658641488 = 3740860616275 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join152576_2048 :
    refinedDecayTerminal 2048 4569097474785 = 4134290361753 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step152576, step153600]


/-- Compose the two verified terminal values. -/
private theorem join154624_2048 :
    refinedDecayTerminal 2048 4134290361753 = 3740860616275 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step154624, step155648]


/-- Compose the two verified terminal values. -/
private theorem join152576_4096 :
    refinedDecayTerminal 4096 4569097474785 = 3740860616275 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join152576_2048, join154624_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal152576 : refinedDecayTerminal 4096 4569097474785 = 3740860616275 :=
  join152576_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
