/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 279552 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step279552 : refinedDecayTerminal 1024 9272666408 = 8820433111 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step280576 : refinedDecayTerminal 1024 8820433111 = 8390255526 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step281600 : refinedDecayTerminal 1024 8390255526 = 7981057935 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step282624 : refinedDecayTerminal 1024 7981057935 = 7591817158 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join279552_2048 :
    refinedDecayTerminal 2048 9272666408 = 8390255526 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step279552, step280576]


/-- Compose the two verified terminal values. -/
private theorem join281600_2048 :
    refinedDecayTerminal 2048 8390255526 = 7591817158 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step281600, step282624]


/-- Compose the two verified terminal values. -/
private theorem join279552_4096 :
    refinedDecayTerminal 4096 9272666408 = 7591817158 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join279552_2048, join281600_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal279552 : refinedDecayTerminal 4096 9272666408 = 7591817158 :=
  join279552_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
