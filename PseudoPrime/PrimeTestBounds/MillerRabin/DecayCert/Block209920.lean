/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 209920 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step209920 : refinedDecayTerminal 1024 277847103404 = 264296340271 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step210944 : refinedDecayTerminal 1024 264296340271 = 251406455648 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step211968 : refinedDecayTerminal 1024 251406455648 = 239145218118 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step212992 : refinedDecayTerminal 1024 239145218118 = 227481968218 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join209920_2048 :
    refinedDecayTerminal 2048 277847103404 = 251406455648 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step209920, step210944]


/-- Compose the two verified terminal values. -/
private theorem join211968_2048 :
    refinedDecayTerminal 2048 251406455648 = 227481968218 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step211968, step212992]


/-- Compose the two verified terminal values. -/
private theorem join209920_4096 :
    refinedDecayTerminal 4096 277847103404 = 227481968218 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join209920_2048, join211968_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal209920 : refinedDecayTerminal 4096 277847103404 = 227481968218 :=
  join209920_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
