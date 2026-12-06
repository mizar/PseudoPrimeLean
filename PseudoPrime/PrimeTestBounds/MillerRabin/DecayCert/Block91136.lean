/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 91136 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step91136 : refinedDecayTerminal 1024 91772776090873 = 87296964984897 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step92160 : refinedDecayTerminal 1024 87296964984897 = 83039441762414 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step93184 : refinedDecayTerminal 1024 83039441762414 = 78989560397719 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step94208 : refinedDecayTerminal 1024 78989560397719 = 75137194077927 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join91136_2048 :
    refinedDecayTerminal 2048 91772776090873 = 83039441762414 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step91136, step92160]


/-- Compose the two verified terminal values. -/
private theorem join93184_2048 :
    refinedDecayTerminal 2048 83039441762414 = 75137194077927 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step93184, step94208]


/-- Compose the two verified terminal values. -/
private theorem join91136_4096 :
    refinedDecayTerminal 4096 91772776090873 = 75137194077927 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join91136_2048, join93184_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal91136 : refinedDecayTerminal 4096 91772776090873 = 75137194077927 :=
  join91136_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
