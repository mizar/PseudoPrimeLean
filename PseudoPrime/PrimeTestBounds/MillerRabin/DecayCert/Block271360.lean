/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 271360 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step271360 : refinedDecayTerminal 1024 13833192732 = 13158539970 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step272384 : refinedDecayTerminal 1024 13158539970 = 12516790410 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step273408 : refinedDecayTerminal 1024 12516790410 = 11906339350 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step274432 : refinedDecayTerminal 1024 11906339350 = 11325660344 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join271360_2048 :
    refinedDecayTerminal 2048 13833192732 = 12516790410 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step271360, step272384]


/-- Compose the two verified terminal values. -/
private theorem join273408_2048 :
    refinedDecayTerminal 2048 12516790410 = 11325660344 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step273408, step274432]


/-- Compose the two verified terminal values. -/
private theorem join271360_4096 :
    refinedDecayTerminal 4096 13833192732 = 11325660344 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join271360_2048, join273408_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal271360 : refinedDecayTerminal 4096 13833192732 = 11325660344 :=
  join271360_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
