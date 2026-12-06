/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 230400 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step230400 : refinedDecayTerminal 1024 102214237088 = 97229189908 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step231424 : refinedDecayTerminal 1024 97229189908 = 92487266353 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step232448 : refinedDecayTerminal 1024 92487266353 = 87976609150 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step233472 : refinedDecayTerminal 1024 87976609150 = 83685939297 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join230400_2048 :
    refinedDecayTerminal 2048 102214237088 = 92487266353 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step230400, step231424]


/-- Compose the two verified terminal values. -/
private theorem join232448_2048 :
    refinedDecayTerminal 2048 92487266353 = 83685939297 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step232448, step233472]


/-- Compose the two verified terminal values. -/
private theorem join230400_4096 :
    refinedDecayTerminal 4096 102214237088 = 83685939297 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join230400_2048, join232448_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal230400 : refinedDecayTerminal 4096 102214237088 = 83685939297 :=
  join230400_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
