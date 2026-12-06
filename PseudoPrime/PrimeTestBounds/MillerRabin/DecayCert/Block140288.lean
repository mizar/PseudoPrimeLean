/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 140288 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step140288 : refinedDecayTerminal 1024 8325438410677 = 7919401988028 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step141312 : refinedDecayTerminal 1024 7919401988028 = 7533168195379 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step142336 : refinedDecayTerminal 1024 7533168195379 = 7165771247077 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step143360 : refinedDecayTerminal 1024 7165771247077 = 6816292459387 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join140288_2048 :
    refinedDecayTerminal 2048 8325438410677 = 7533168195379 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step140288, step141312]


/-- Compose the two verified terminal values. -/
private theorem join142336_2048 :
    refinedDecayTerminal 2048 7533168195379 = 6816292459387 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step142336, step143360]


/-- Compose the two verified terminal values. -/
private theorem join140288_4096 :
    refinedDecayTerminal 4096 8325438410677 = 6816292459387 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join140288_2048, join142336_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal140288 : refinedDecayTerminal 4096 8325438410677 = 6816292459387 :=
  join140288_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
