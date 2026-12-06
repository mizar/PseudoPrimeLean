/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 168960 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step168960 : refinedDecayTerminal 1024 2053027834976 = 1952900485930 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step169984 : refinedDecayTerminal 1024 1952900485930 = 1857656405320 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step171008 : refinedDecayTerminal 1024 1857656405320 = 1767057433322 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step172032 : refinedDecayTerminal 1024 1767057433322 = 1680877025348 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join168960_2048 :
    refinedDecayTerminal 2048 2053027834976 = 1857656405320 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step168960, step169984]


/-- Compose the two verified terminal values. -/
private theorem join171008_2048 :
    refinedDecayTerminal 2048 1857656405320 = 1680877025348 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step171008, step172032]


/-- Compose the two verified terminal values. -/
private theorem join168960_4096 :
    refinedDecayTerminal 4096 2053027834976 = 1680877025348 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join168960_2048, join171008_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal168960 : refinedDecayTerminal 4096 2053027834976 = 1680877025348 :=
  join168960_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
