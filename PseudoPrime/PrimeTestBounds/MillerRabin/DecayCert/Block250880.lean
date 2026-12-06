/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 250880 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step250880 : refinedDecayTerminal 1024 37602516389 = 35768620027 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step251904 : refinedDecayTerminal 1024 35768620027 = 34024163847 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step252928 : refinedDecayTerminal 1024 34024163847 = 32364785806 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step253952 : refinedDecayTerminal 1024 32364785806 = 30786336582 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join250880_2048 :
    refinedDecayTerminal 2048 37602516389 = 34024163847 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step250880, step251904]


/-- Compose the two verified terminal values. -/
private theorem join252928_2048 :
    refinedDecayTerminal 2048 34024163847 = 30786336582 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step252928, step253952]


/-- Compose the two verified terminal values. -/
private theorem join250880_4096 :
    refinedDecayTerminal 4096 37602516389 = 30786336582 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join250880_2048, join252928_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal250880 : refinedDecayTerminal 4096 37602516389 = 30786336582 :=
  join250880_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
