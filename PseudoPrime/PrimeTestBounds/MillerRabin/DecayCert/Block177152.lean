/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 177152 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step177152 : refinedDecayTerminal 1024 1376185712735 = 1309068343512 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step178176 : refinedDecayTerminal 1024 1309068343512 = 1245224327016 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step179200 : refinedDecayTerminal 1024 1245224327016 = 1184494019954 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step180224 : refinedDecayTerminal 1024 1184494019954 = 1126725564904 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join177152_2048 :
    refinedDecayTerminal 2048 1376185712735 = 1245224327016 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step177152, step178176]


/-- Compose the two verified terminal values. -/
private theorem join179200_2048 :
    refinedDecayTerminal 2048 1245224327016 = 1126725564904 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step179200, step180224]


/-- Compose the two verified terminal values. -/
private theorem join177152_4096 :
    refinedDecayTerminal 4096 1376185712735 = 1126725564904 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join177152_2048, join179200_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal177152 : refinedDecayTerminal 4096 1376185712735 = 1126725564904 :=
  join177152_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
