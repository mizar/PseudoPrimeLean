/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 119808 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step119808 : refinedDecayTerminal 1024 22630887950154 = 21527166520552 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step120832 : refinedDecayTerminal 1024 21527166520552 = 20477274220274 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step121856 : refinedDecayTerminal 1024 20477274220274 = 19478585771689 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step122880 : refinedDecayTerminal 1024 19478585771689 = 18528603933517 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join119808_2048 :
    refinedDecayTerminal 2048 22630887950154 = 20477274220274 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step119808, step120832]


/-- Compose the two verified terminal values. -/
private theorem join121856_2048 :
    refinedDecayTerminal 2048 20477274220274 = 18528603933517 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step121856, step122880]


/-- Compose the two verified terminal values. -/
private theorem join119808_4096 :
    refinedDecayTerminal 4096 22630887950154 = 18528603933517 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join119808_2048, join121856_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal119808 : refinedDecayTerminal 4096 22630887950154 = 18528603933517 :=
  join119808_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
