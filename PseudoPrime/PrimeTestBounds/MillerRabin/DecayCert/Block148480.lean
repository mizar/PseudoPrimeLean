/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 148480 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step148480 : refinedDecayTerminal 1024 5580708258247 = 5308533904746 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step149504 : refinedDecayTerminal 1024 5308533904746 = 5049633651085 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step150528 : refinedDecayTerminal 1024 5049633651085 = 4803360111809 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step151552 : refinedDecayTerminal 1024 4803360111809 = 4569097474785 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join148480_2048 :
    refinedDecayTerminal 2048 5580708258247 = 5049633651085 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step148480, step149504]


/-- Compose the two verified terminal values. -/
private theorem join150528_2048 :
    refinedDecayTerminal 2048 5049633651085 = 4569097474785 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step150528, step151552]


/-- Compose the two verified terminal values. -/
private theorem join148480_4096 :
    refinedDecayTerminal 4096 5580708258247 = 4569097474785 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join148480_2048, join150528_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal148480 : refinedDecayTerminal 4096 5580708258247 = 4569097474785 :=
  join148480_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
