/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 242688 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step242688 : refinedDecayTerminal 1024 56096362690 = 53360510796 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step243712 : refinedDecayTerminal 1024 53360510796 = 50758087978 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step244736 : refinedDecayTerminal 1024 50758087978 = 48282586812 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step245760 : refinedDecayTerminal 1024 48282586812 = 45927817277 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join242688_2048 :
    refinedDecayTerminal 2048 56096362690 = 50758087978 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step242688, step243712]


/-- Compose the two verified terminal values. -/
private theorem join244736_2048 :
    refinedDecayTerminal 2048 50758087978 = 45927817277 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step244736, step245760]


/-- Compose the two verified terminal values. -/
private theorem join242688_4096 :
    refinedDecayTerminal 4096 56096362690 = 45927817277 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join242688_2048, join244736_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal242688 : refinedDecayTerminal 4096 56096362690 = 45927817277 :=
  join242688_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
