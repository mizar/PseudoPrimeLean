/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 254976 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step254976 : refinedDecayTerminal 1024 30786336582 = 29284869226 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step256000 : refinedDecayTerminal 1024 29284869226 = 27856629296 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step257024 : refinedDecayTerminal 1024 27856629296 = 26498045459 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step258048 : refinedDecayTerminal 1024 26498045459 = 25205720539 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join254976_2048 :
    refinedDecayTerminal 2048 30786336582 = 27856629296 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step254976, step256000]


/-- Compose the two verified terminal values. -/
private theorem join257024_2048 :
    refinedDecayTerminal 2048 27856629296 = 25205720539 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step257024, step258048]


/-- Compose the two verified terminal values. -/
private theorem join254976_4096 :
    refinedDecayTerminal 4096 30786336582 = 25205720539 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join254976_2048, join257024_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal254976 : refinedDecayTerminal 4096 30786336582 = 25205720539 :=
  join254976_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
