/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 234496 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step234496 : refinedDecayTerminal 1024 83685939297 = 79604527872 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step235520 : refinedDecayTerminal 1024 79604527872 = 75722169235 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step236544 : refinedDecayTerminal 1024 75722169235 = 72029155475 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step237568 : refinedDecayTerminal 1024 72029155475 = 68516252112 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join234496_2048 :
    refinedDecayTerminal 2048 83685939297 = 75722169235 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step234496, step235520]


/-- Compose the two verified terminal values. -/
private theorem join236544_2048 :
    refinedDecayTerminal 2048 75722169235 = 68516252112 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step236544, step237568]


/-- Compose the two verified terminal values. -/
private theorem join234496_4096 :
    refinedDecayTerminal 4096 83685939297 = 68516252112 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join234496_2048, join236544_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal234496 : refinedDecayTerminal 4096 83685939297 = 68516252112 :=
  join234496_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
