/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 205824 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step205824 : refinedDecayTerminal 1024 339363218489 = 322812279016 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step206848 : refinedDecayTerminal 1024 322812279016 = 307068538382 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step207872 : refinedDecayTerminal 1024 307068538382 = 292092629029 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step208896 : refinedDecayTerminal 1024 292092629029 = 277847103404 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join205824_2048 :
    refinedDecayTerminal 2048 339363218489 = 307068538382 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step205824, step206848]


/-- Compose the two verified terminal values. -/
private theorem join207872_2048 :
    refinedDecayTerminal 2048 307068538382 = 277847103404 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step207872, step208896]


/-- Compose the two verified terminal values. -/
private theorem join205824_4096 :
    refinedDecayTerminal 4096 339363218489 = 277847103404 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join205824_2048, join207872_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal205824 : refinedDecayTerminal 4096 339363218489 = 277847103404 :=
  join205824_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
