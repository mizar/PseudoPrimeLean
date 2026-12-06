/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 275456 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step275456 : refinedDecayTerminal 1024 11325660344 = 10773301374 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step276480 : refinedDecayTerminal 1024 10773301374 = 10247881260 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step277504 : refinedDecayTerminal 1024 10247881260 = 9748086190 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step278528 : refinedDecayTerminal 1024 9748086190 = 9272666408 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join275456_2048 :
    refinedDecayTerminal 2048 11325660344 = 10247881260 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step275456, step276480]


/-- Compose the two verified terminal values. -/
private theorem join277504_2048 :
    refinedDecayTerminal 2048 10247881260 = 9272666408 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step277504, step278528]


/-- Compose the two verified terminal values. -/
private theorem join275456_4096 :
    refinedDecayTerminal 4096 11325660344 = 9272666408 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join275456_2048, join277504_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal275456 : refinedDecayTerminal 4096 11325660344 = 9272666408 :=
  join275456_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
