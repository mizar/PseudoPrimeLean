/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 263168 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step263168 : refinedDecayTerminal 1024 20636698568 = 19630234901 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step264192 : refinedDecayTerminal 1024 19630234901 = 18672857059 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step265216 : refinedDecayTerminal 1024 18672857059 = 17762171082 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step266240 : refinedDecayTerminal 1024 17762171082 = 16895899776 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join263168_2048 :
    refinedDecayTerminal 2048 20636698568 = 18672857059 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step263168, step264192]


/-- Compose the two verified terminal values. -/
private theorem join265216_2048 :
    refinedDecayTerminal 2048 18672857059 = 16895899776 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step265216, step266240]


/-- Compose the two verified terminal values. -/
private theorem join263168_4096 :
    refinedDecayTerminal 4096 20636698568 = 16895899776 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join263168_2048, join265216_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal263168 : refinedDecayTerminal 4096 20636698568 = 16895899776 :=
  join263168_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
