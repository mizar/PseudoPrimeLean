/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 267264 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step267264 : refinedDecayTerminal 1024 16895899776 = 16071877007 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step268288 : refinedDecayTerminal 1024 16071877007 = 15288042317 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step269312 : refinedDecayTerminal 1024 15288042317 = 14542435683 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step270336 : refinedDecayTerminal 1024 14542435683 = 13833192732 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join267264_2048 :
    refinedDecayTerminal 2048 16895899776 = 15288042317 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step267264, step268288]


/-- Compose the two verified terminal values. -/
private theorem join269312_2048 :
    refinedDecayTerminal 2048 15288042317 = 13833192732 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step269312, step270336]


/-- Compose the two verified terminal values. -/
private theorem join267264_4096 :
    refinedDecayTerminal 4096 16895899776 = 13833192732 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join267264_2048, join269312_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal267264 : refinedDecayTerminal 4096 16895899776 = 13833192732 :=
  join267264_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
