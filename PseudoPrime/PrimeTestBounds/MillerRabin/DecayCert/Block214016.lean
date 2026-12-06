/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 214016 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step214016 : refinedDecayTerminal 1024 227481968218 = 216387541705 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step215040 : refinedDecayTerminal 1024 216387541705 = 205834196774 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step216064 : refinedDecayTerminal 1024 205834196774 = 195795544537 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step217088 : refinedDecayTerminal 1024 195795544537 = 186246483132 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join214016_2048 :
    refinedDecayTerminal 2048 227481968218 = 205834196774 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step214016, step215040]


/-- Compose the two verified terminal values. -/
private theorem join216064_2048 :
    refinedDecayTerminal 2048 205834196774 = 186246483132 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step216064, step217088]


/-- Compose the two verified terminal values. -/
private theorem join214016_4096 :
    refinedDecayTerminal 4096 227481968218 = 186246483132 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join214016_2048, join216064_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal214016 : refinedDecayTerminal 4096 227481968218 = 186246483132 :=
  join214016_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
