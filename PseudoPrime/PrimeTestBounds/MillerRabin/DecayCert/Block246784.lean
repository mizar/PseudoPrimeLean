/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 246784 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step246784 : refinedDecayTerminal 1024 45927817277 = 43687891198 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step247808 : refinedDecayTerminal 1024 43687891198 = 41557207590 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step248832 : refinedDecayTerminal 1024 41557207590 = 39530438649 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step249856 : refinedDecayTerminal 1024 39530438649 = 37602516389 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join246784_2048 :
    refinedDecayTerminal 2048 45927817277 = 41557207590 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step246784, step247808]


/-- Compose the two verified terminal values. -/
private theorem join248832_2048 :
    refinedDecayTerminal 2048 41557207590 = 37602516389 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step248832, step249856]


/-- Compose the two verified terminal values. -/
private theorem join246784_4096 :
    refinedDecayTerminal 4096 45927817277 = 37602516389 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join246784_2048, join248832_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal246784 : refinedDecayTerminal 4096 45927817277 = 37602516389 :=
  join246784_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
