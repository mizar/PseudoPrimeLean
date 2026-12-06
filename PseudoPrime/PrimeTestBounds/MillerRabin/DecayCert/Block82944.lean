/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 82944 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step82944 : refinedDecayTerminal 1024 136908893954344 = 130231768403943 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step83968 : refinedDecayTerminal 1024 130231768403943 = 123880290109353 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step84992 : refinedDecayTerminal 1024 123880290109353 = 117838577066539 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step86016 : refinedDecayTerminal 1024 117838577066539 = 112091521845897 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join82944_2048 :
    refinedDecayTerminal 2048 136908893954344 = 123880290109353 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step82944, step83968]


/-- Compose the two verified terminal values. -/
private theorem join84992_2048 :
    refinedDecayTerminal 2048 123880290109353 = 112091521845897 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step84992, step86016]


/-- Compose the two verified terminal values. -/
private theorem join82944_4096 :
    refinedDecayTerminal 4096 136908893954344 = 112091521845897 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join82944_2048, join84992_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal82944 : refinedDecayTerminal 4096 136908893954344 = 112091521845897 :=
  join82944_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
