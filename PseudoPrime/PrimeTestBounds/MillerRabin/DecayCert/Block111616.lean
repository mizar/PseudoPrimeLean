/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 111616 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step111616 : refinedDecayTerminal 1024 33761317576336 = 32114758688200 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step112640 : refinedDecayTerminal 1024 32114758688200 = 30548503424645 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step113664 : refinedDecayTerminal 1024 30548503424645 = 29058635331687 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step114688 : refinedDecayTerminal 1024 29058635331687 = 27641428963045 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join111616_2048 :
    refinedDecayTerminal 2048 33761317576336 = 30548503424645 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step111616, step112640]


/-- Compose the two verified terminal values. -/
private theorem join113664_2048 :
    refinedDecayTerminal 2048 30548503424645 = 27641428963045 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step113664, step114688]


/-- Compose the two verified terminal values. -/
private theorem join111616_4096 :
    refinedDecayTerminal 4096 33761317576336 = 27641428963045 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join111616_2048, join113664_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal111616 : refinedDecayTerminal 4096 33761317576336 = 27641428963045 :=
  join111616_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
