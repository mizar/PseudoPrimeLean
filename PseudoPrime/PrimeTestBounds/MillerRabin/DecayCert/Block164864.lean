/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 164864 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step164864 : refinedDecayTerminal 1024 2507573860310 = 2385278040006 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step165888 : refinedDecayTerminal 1024 2385278040006 = 2268946657256 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step166912 : refinedDecayTerminal 1024 2268946657256 = 2158288822994 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step167936 : refinedDecayTerminal 1024 2158288822994 = 2053027834976 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join164864_2048 :
    refinedDecayTerminal 2048 2507573860310 = 2268946657256 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step164864, step165888]


/-- Compose the two verified terminal values. -/
private theorem join166912_2048 :
    refinedDecayTerminal 2048 2268946657256 = 2053027834976 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step166912, step167936]


/-- Compose the two verified terminal values. -/
private theorem join164864_4096 :
    refinedDecayTerminal 4096 2507573860310 = 2053027834976 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join164864_2048, join166912_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal164864 : refinedDecayTerminal 4096 2507573860310 = 2053027834976 :=
  join164864_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
