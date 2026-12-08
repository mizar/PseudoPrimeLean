/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineCubicEnergy
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! # Kernel certificates for consecutive cubic interpolation pieces. -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.NormCert

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check96 :
    refinedCubicEnergyDiff 96 12417 128 (refinedSplineSample 12545) =
      12780585128063275278045890 := by
  decide_cbv

private theorem row96 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (12417 + j) ^ 2 +
          refinedSplineSample (12417 + j) * refinedSplineSample (12417 + j + 1))) =
      12780585128063275278045890 :=
  ((refined_cubic_energy_diff_eq 96 12417 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check96

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check97 :
    refinedCubicEnergyDiff 97 12545 128 (refinedSplineSample 12673) =
      13849931676888966191584679 := by
  decide_cbv

private theorem row97 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (12545 + j) ^ 2 +
          refinedSplineSample (12545 + j) * refinedSplineSample (12545 + j + 1))) =
      13849931676888966191584679 :=
  ((refined_cubic_energy_diff_eq 97 12545 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check97

private theorem through97 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (12417 + j) ^ 2 +
          refinedSplineSample (12417 + j) * refinedSplineSample (12417 + j + 1))) =
      26630516804952241469630569 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row96]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row97]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check98 :
    refinedCubicEnergyDiff 98 12673 128 (refinedSplineSample 12801) =
      13809237886633012190135805 := by
  decide_cbv

private theorem row98 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (12673 + j) ^ 2 +
          refinedSplineSample (12673 + j) * refinedSplineSample (12673 + j + 1))) =
      13809237886633012190135805 :=
  ((refined_cubic_energy_diff_eq 98 12673 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check98

private theorem through98 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (12417 + j) ^ 2 +
          refinedSplineSample (12417 + j) * refinedSplineSample (12417 + j + 1))) =
      40439754691585253659766374 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through97]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row98]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check99 :
    refinedCubicEnergyDiff 99 12801 128 (refinedSplineSample 12929) =
      12541153758978069695432429 := by
  decide_cbv

private theorem row99 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (12801 + j) ^ 2 +
          refinedSplineSample (12801 + j) * refinedSplineSample (12801 + j + 1))) =
      12541153758978069695432429 :=
  ((refined_cubic_energy_diff_eq 99 12801 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check99

private theorem through99 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (12417 + j) ^ 2 +
          refinedSplineSample (12417 + j) * refinedSplineSample (12417 + j + 1))) =
      52980908450563323355198803 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through98]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row99]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check100 :
    refinedCubicEnergyDiff 100 12929 128 (refinedSplineSample 13057) =
      10150953298787346081718814 := by
  decide_cbv

private theorem row100 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (12929 + j) ^ 2 +
          refinedSplineSample (12929 + j) * refinedSplineSample (12929 + j + 1))) =
      10150953298787346081718814 :=
  ((refined_cubic_energy_diff_eq 100 12929 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check100

private theorem through100 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (12417 + j) ^ 2 +
          refinedSplineSample (12417 + j) * refinedSplineSample (12417 + j + 1))) =
      63131861749350669436917617 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through99]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row100]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check101 :
    refinedCubicEnergyDiff 101 13057 128 (refinedSplineSample 13185) =
      7001810224325757228525303 := by
  decide_cbv

private theorem row101 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (13057 + j) ^ 2 +
          refinedSplineSample (13057 + j) * refinedSplineSample (13057 + j + 1))) =
      7001810224325757228525303 :=
  ((refined_cubic_energy_diff_eq 101 13057 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check101

private theorem through101 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (12417 + j) ^ 2 +
          refinedSplineSample (12417 + j) * refinedSplineSample (12417 + j + 1))) =
      70133671973676426665442920 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through100]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row101]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check102 :
    refinedCubicEnergyDiff 102 13185 128 (refinedSplineSample 13313) =
      3755509695499007833136623 := by
  decide_cbv

private theorem row102 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (13185 + j) ^ 2 +
          refinedSplineSample (13185 + j) * refinedSplineSample (13185 + j + 1))) =
      3755509695499007833136623 :=
  ((refined_cubic_energy_diff_eq 102 13185 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check102

private theorem through102 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (12417 + j) ^ 2 +
          refinedSplineSample (12417 + j) * refinedSplineSample (12417 + j + 1))) =
      73889181669175434498579543 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through101]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row102]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check103 :
    refinedCubicEnergyDiff 103 13313 128 (refinedSplineSample 13441) =
      1220670836161688274241003 := by
  decide_cbv

private theorem row103 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (13313 + j) ^ 2 +
          refinedSplineSample (13313 + j) * refinedSplineSample (13313 + j + 1))) =
      1220670836161688274241003 :=
  ((refined_cubic_energy_diff_eq 103 13313 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check103

private theorem through103 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (12417 + j) ^ 2 +
          refinedSplineSample (12417 + j) * refinedSplineSample (12417 + j + 1))) =
      75109852505337122772820546 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through102]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row103]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_96 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (12417 + j) ^ 2 +
          refinedSplineSample (12417 + j) * refinedSplineSample (12417 + j + 1))) =
      75109852505337122772820546 :=
  through103

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
