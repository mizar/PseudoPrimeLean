/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 103424 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step103424 : refinedDecayTerminal 1024 50365967389286 = 47909590173658 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step104448 : refinedDecayTerminal 1024 47909590173658 = 45573011888521 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step105472 : refinedDecayTerminal 1024 45573011888521 = 43350389871063 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step106496 : refinedDecayTerminal 1024 43350389871063 = 41236166408522 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join103424_2048 :
    refinedDecayTerminal 2048 50365967389286 = 45573011888521 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step103424, step104448]


/-- Compose the two verified terminal values. -/
private theorem join105472_2048 :
    refinedDecayTerminal 2048 45573011888521 = 41236166408522 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step105472, step106496]


/-- Compose the two verified terminal values. -/
private theorem join103424_4096 :
    refinedDecayTerminal 4096 50365967389286 = 41236166408522 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join103424_2048, join105472_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal103424 : refinedDecayTerminal 4096 50365967389286 = 41236166408522 :=
  join103424_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
