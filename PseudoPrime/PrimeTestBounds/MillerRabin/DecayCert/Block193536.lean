/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 193536 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step193536 : refinedDecayTerminal 1024 618360100619 = 588202322628 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step194560 : refinedDecayTerminal 1024 588202322628 = 559515356833 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step195584 : refinedDecayTerminal 1024 559515356833 = 532227470887 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step196608 : refinedDecayTerminal 1024 532227470887 = 506270430830 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join193536_2048 :
    refinedDecayTerminal 2048 618360100619 = 559515356833 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step193536, step194560]


/-- Compose the two verified terminal values. -/
private theorem join195584_2048 :
    refinedDecayTerminal 2048 559515356833 = 506270430830 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step195584, step196608]


/-- Compose the two verified terminal values. -/
private theorem join193536_4096 :
    refinedDecayTerminal 4096 618360100619 = 506270430830 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join193536_2048, join195584_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal193536 : refinedDecayTerminal 4096 618360100619 = 506270430830 :=
  join193536_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
