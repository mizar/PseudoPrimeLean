/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 185344 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step185344 : refinedDecayTerminal 1024 922484870228 = 877494752206 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step186368 : refinedDecayTerminal 1024 877494752206 = 834698828130 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step187392 : refinedDecayTerminal 1024 834698828130 = 793990085894 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step188416 : refinedDecayTerminal 1024 793990085894 = 755266732449 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join185344_2048 :
    refinedDecayTerminal 2048 922484870228 = 834698828130 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step185344, step186368]


/-- Compose the two verified terminal values. -/
private theorem join187392_2048 :
    refinedDecayTerminal 2048 834698828130 = 755266732449 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step187392, step188416]


/-- Compose the two verified terminal values. -/
private theorem join185344_4096 :
    refinedDecayTerminal 4096 922484870228 = 755266732449 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join185344_2048, join187392_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal185344 : refinedDecayTerminal 4096 922484870228 = 755266732449 :=
  join185344_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
