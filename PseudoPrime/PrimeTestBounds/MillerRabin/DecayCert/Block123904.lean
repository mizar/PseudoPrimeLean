/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 123904 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step123904 : refinedDecayTerminal 1024 18528603933517 = 17624953256305 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step124928 : refinedDecayTerminal 1024 17624953256305 = 16765374142681 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step125952 : refinedDecayTerminal 1024 16765374142681 = 15947717197131 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step126976 : refinedDecayTerminal 1024 15947717197131 = 15169937851378 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join123904_2048 :
    refinedDecayTerminal 2048 18528603933517 = 16765374142681 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step123904, step124928]


/-- Compose the two verified terminal values. -/
private theorem join125952_2048 :
    refinedDecayTerminal 2048 16765374142681 = 15169937851378 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step125952, step126976]


/-- Compose the two verified terminal values. -/
private theorem join123904_4096 :
    refinedDecayTerminal 4096 18528603933517 = 15169937851378 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join123904_2048, join125952_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal123904 : refinedDecayTerminal 4096 18528603933517 = 15169937851378 :=
  join123904_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
