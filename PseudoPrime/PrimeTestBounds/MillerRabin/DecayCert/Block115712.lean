/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 115712 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step115712 : refinedDecayTerminal 1024 27641428963045 = 26293340564631 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step116736 : refinedDecayTerminal 1024 26293340564631 = 25010999213225 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step117760 : refinedDecayTerminal 1024 25010999213225 = 23791198387546 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step118784 : refinedDecayTerminal 1024 23791198387546 = 22630887950154 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join115712_2048 :
    refinedDecayTerminal 2048 27641428963045 = 25010999213225 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step115712, step116736]


/-- Compose the two verified terminal values. -/
private theorem join117760_2048 :
    refinedDecayTerminal 2048 25010999213225 = 22630887950154 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step117760, step118784]


/-- Compose the two verified terminal values. -/
private theorem join115712_4096 :
    refinedDecayTerminal 4096 27641428963045 = 22630887950154 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join115712_2048, join117760_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal115712 : refinedDecayTerminal 4096 27641428963045 = 22630887950154 :=
  join115712_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
