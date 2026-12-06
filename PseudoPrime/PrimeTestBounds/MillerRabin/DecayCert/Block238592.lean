/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 238592 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step238592 : refinedDecayTerminal 1024 68516252112 = 65174675065 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step239616 : refinedDecayTerminal 1024 65174675065 = 61996068656 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step240640 : refinedDecayTerminal 1024 61996068656 = 58972484711 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step241664 : refinedDecayTerminal 1024 58972484711 = 56096362690 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join238592_2048 :
    refinedDecayTerminal 2048 68516252112 = 61996068656 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step238592, step239616]


/-- Compose the two verified terminal values. -/
private theorem join240640_2048 :
    refinedDecayTerminal 2048 61996068656 = 56096362690 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step240640, step241664]


/-- Compose the two verified terminal values. -/
private theorem join238592_4096 :
    refinedDecayTerminal 4096 68516252112 = 56096362690 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join238592_2048, join240640_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal238592 : refinedDecayTerminal 4096 68516252112 = 56096362690 :=
  join238592_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
