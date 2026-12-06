/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 189440 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step189440 : refinedDecayTerminal 1024 755266732449 = 718431939257 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step190464 : refinedDecayTerminal 1024 718431939257 = 683393600117 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step191488 : refinedDecayTerminal 1024 683393600117 = 650064100947 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step192512 : refinedDecayTerminal 1024 650064100947 = 618360100619 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join189440_2048 :
    refinedDecayTerminal 2048 755266732449 = 683393600117 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step189440, step190464]


/-- Compose the two verified terminal values. -/
private theorem join191488_2048 :
    refinedDecayTerminal 2048 683393600117 = 618360100619 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step191488, step192512]


/-- Compose the two verified terminal values. -/
private theorem join189440_4096 :
    refinedDecayTerminal 4096 755266732449 = 618360100619 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join189440_2048, join191488_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal189440 : refinedDecayTerminal 4096 755266732449 = 618360100619 :=
  join189440_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
