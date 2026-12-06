/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 70656 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step70656 : refinedDecayTerminal 1024 249464269644671 = 237297753645232 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step71680 : refinedDecayTerminal 1024 237297753645232 = 225724605633011 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step72704 : refinedDecayTerminal 1024 225724605633011 = 214715886709806 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step73728 : refinedDecayTerminal 1024 214715886709806 = 204244069344093 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join70656_2048 :
    refinedDecayTerminal 2048 249464269644671 = 225724605633011 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step70656, step71680]


/-- Compose the two verified terminal values. -/
private theorem join72704_2048 :
    refinedDecayTerminal 2048 225724605633011 = 204244069344093 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step72704, step73728]


/-- Compose the two verified terminal values. -/
private theorem join70656_4096 :
    refinedDecayTerminal 4096 249464269644671 = 204244069344093 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join70656_2048, join72704_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal70656 : refinedDecayTerminal 4096 249464269644671 = 204244069344093 :=
  join70656_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
