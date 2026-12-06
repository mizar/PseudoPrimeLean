/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 173056 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step173056 : refinedDecayTerminal 1024 1680877025348 = 1598899685467 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step174080 : refinedDecayTerminal 1024 1598899685467 = 1520920427628 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step175104 : refinedDecayTerminal 1024 1520920427628 = 1446744263062 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step176128 : refinedDecayTerminal 1024 1446744263062 = 1376185712735 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join173056_2048 :
    refinedDecayTerminal 2048 1680877025348 = 1520920427628 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step173056, step174080]


/-- Compose the two verified terminal values. -/
private theorem join175104_2048 :
    refinedDecayTerminal 2048 1520920427628 = 1376185712735 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step175104, step176128]


/-- Compose the two verified terminal values. -/
private theorem join173056_4096 :
    refinedDecayTerminal 4096 1680877025348 = 1376185712735 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join173056_2048, join175104_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal173056 : refinedDecayTerminal 4096 1680877025348 = 1376185712735 :=
  join173056_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
