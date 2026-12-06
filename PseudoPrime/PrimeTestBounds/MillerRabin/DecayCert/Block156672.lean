/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 156672 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step156672 : refinedDecayTerminal 1024 3740860616275 = 3558416691125 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step157696 : refinedDecayTerminal 1024 3558416691125 = 3384870661193 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step158720 : refinedDecayTerminal 1024 3384870661193 = 3219788571018 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step159744 : refinedDecayTerminal 1024 3219788571018 = 3062757629383 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join156672_2048 :
    refinedDecayTerminal 2048 3740860616275 = 3384870661193 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step156672, step157696]


/-- Compose the two verified terminal values. -/
private theorem join158720_2048 :
    refinedDecayTerminal 2048 3384870661193 = 3062757629383 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step158720, step159744]


/-- Compose the two verified terminal values. -/
private theorem join156672_4096 :
    refinedDecayTerminal 4096 3740860616275 = 3062757629383 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join156672_2048, join158720_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal156672 : refinedDecayTerminal 4096 3740860616275 = 3062757629383 :=
  join156672_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
