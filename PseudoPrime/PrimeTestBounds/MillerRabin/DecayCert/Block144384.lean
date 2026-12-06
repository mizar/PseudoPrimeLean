/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 144384 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step144384 : refinedDecayTerminal 1024 6816292459387 = 6483857953306 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step145408 : refinedDecayTerminal 1024 6483857953306 = 6167636469418 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step146432 : refinedDecayTerminal 1024 6167636469418 = 5866837289266 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step147456 : refinedDecayTerminal 1024 5866837289266 = 5580708258247 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join144384_2048 :
    refinedDecayTerminal 2048 6816292459387 = 6167636469418 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step144384, step145408]


/-- Compose the two verified terminal values. -/
private theorem join146432_2048 :
    refinedDecayTerminal 2048 6167636469418 = 5580708258247 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step146432, step147456]


/-- Compose the two verified terminal values. -/
private theorem join144384_4096 :
    refinedDecayTerminal 4096 6816292459387 = 5580708258247 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join144384_2048, join146432_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal144384 : refinedDecayTerminal 4096 6816292459387 = 5580708258247 :=
  join144384_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
