/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 222208 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step222208 : refinedDecayTerminal 1024 152485723357 = 145048906889 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step223232 : refinedDecayTerminal 1024 145048906889 = 137974788216 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step224256 : refinedDecayTerminal 1024 137974788216 = 131245678385 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step225280 : refinedDecayTerminal 1024 131245678385 = 124844751122 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join222208_2048 :
    refinedDecayTerminal 2048 152485723357 = 137974788216 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step222208, step223232]


/-- Compose the two verified terminal values. -/
private theorem join224256_2048 :
    refinedDecayTerminal 2048 137974788216 = 124844751122 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step224256, step225280]


/-- Compose the two verified terminal values. -/
private theorem join222208_4096 :
    refinedDecayTerminal 4096 152485723357 = 124844751122 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join222208_2048, join224256_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal222208 : refinedDecayTerminal 4096 152485723357 = 124844751122 :=
  join222208_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
