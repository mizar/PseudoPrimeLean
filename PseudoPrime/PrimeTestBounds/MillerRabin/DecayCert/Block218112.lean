/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 218112 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step218112 : refinedDecayTerminal 1024 186246483132 = 177163134939 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step219136 : refinedDecayTerminal 1024 177163134939 = 168522786883 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step220160 : refinedDecayTerminal 1024 168522786883 = 160303833589 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step221184 : refinedDecayTerminal 1024 160303833589 = 152485723357 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join218112_2048 :
    refinedDecayTerminal 2048 186246483132 = 168522786883 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step218112, step219136]


/-- Compose the two verified terminal values. -/
private theorem join220160_2048 :
    refinedDecayTerminal 2048 168522786883 = 152485723357 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step220160, step221184]


/-- Compose the two verified terminal values. -/
private theorem join218112_4096 :
    refinedDecayTerminal 4096 186246483132 = 152485723357 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join218112_2048, join220160_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal218112 : refinedDecayTerminal 4096 186246483132 = 152485723357 :=
  join218112_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
