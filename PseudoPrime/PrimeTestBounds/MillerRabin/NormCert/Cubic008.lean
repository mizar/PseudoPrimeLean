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
private theorem check8 :
    refinedCubicEnergyDiff 8 1153 128 (refinedSplineSample 1281) = 848942930554102577201 := by
  decide_cbv

private theorem row8 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (1153 + j) ^ 2 +
          refinedSplineSample (1153 + j) * refinedSplineSample (1153 + j + 1))) =
      848942930554102577201 :=
  ((refined_cubic_energy_diff_eq 8 1153 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check8

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check9 :
    refinedCubicEnergyDiff 9 1281 128 (refinedSplineSample 1409) = 1405646312611378668040 := by
  decide_cbv

private theorem row9 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (1281 + j) ^ 2 +
          refinedSplineSample (1281 + j) * refinedSplineSample (1281 + j + 1))) =
      1405646312611378668040 :=
  ((refined_cubic_energy_diff_eq 9 1281 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check9

private theorem through9 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (1153 + j) ^ 2 +
          refinedSplineSample (1153 + j) * refinedSplineSample (1153 + j + 1))) =
      2254589243165481245241 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row8]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row9]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check10 :
    refinedCubicEnergyDiff 10 1409 128 (refinedSplineSample 1537) = 1474427630929541561933 := by
  decide_cbv

private theorem row10 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (1409 + j) ^ 2 +
          refinedSplineSample (1409 + j) * refinedSplineSample (1409 + j + 1))) =
      1474427630929541561933 :=
  ((refined_cubic_energy_diff_eq 10 1409 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check10

private theorem through10 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (1153 + j) ^ 2 +
          refinedSplineSample (1153 + j) * refinedSplineSample (1153 + j + 1))) =
      3729016874095022807174 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through9]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row10]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check11 :
    refinedCubicEnergyDiff 11 1537 128 (refinedSplineSample 1665) = 1145019125911678613575 := by
  decide_cbv

private theorem row11 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (1537 + j) ^ 2 +
          refinedSplineSample (1537 + j) * refinedSplineSample (1537 + j + 1))) =
      1145019125911678613575 :=
  ((refined_cubic_energy_diff_eq 11 1537 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check11

private theorem through11 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (1153 + j) ^ 2 +
          refinedSplineSample (1153 + j) * refinedSplineSample (1153 + j + 1))) =
      4874036000006701420749 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through10]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row11]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check12 :
    refinedCubicEnergyDiff 12 1665 128 (refinedSplineSample 1793) = 687494588068572228321 := by
  decide_cbv

private theorem row12 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (1665 + j) ^ 2 +
          refinedSplineSample (1665 + j) * refinedSplineSample (1665 + j + 1))) =
      687494588068572228321 :=
  ((refined_cubic_energy_diff_eq 12 1665 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check12

private theorem through12 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (1153 + j) ^ 2 +
          refinedSplineSample (1153 + j) * refinedSplineSample (1153 + j + 1))) =
      5561530588075273649070 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through11]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row12]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check13 :
    refinedCubicEnergyDiff 13 1793 128 (refinedSplineSample 1921) = 261942945766739431120 := by
  decide_cbv

private theorem row13 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (1793 + j) ^ 2 +
          refinedSplineSample (1793 + j) * refinedSplineSample (1793 + j + 1))) =
      261942945766739431120 :=
  ((refined_cubic_energy_diff_eq 13 1793 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check13

private theorem through13 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (1153 + j) ^ 2 +
          refinedSplineSample (1153 + j) * refinedSplineSample (1153 + j + 1))) =
      5823473533842013080190 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through12]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row13]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check14 :
    refinedCubicEnergyDiff 14 1921 128 (refinedSplineSample 2049) = 33731259861023521644 := by
  decide_cbv

private theorem row14 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (1921 + j) ^ 2 +
          refinedSplineSample (1921 + j) * refinedSplineSample (1921 + j + 1))) =
      33731259861023521644 :=
  ((refined_cubic_energy_diff_eq 14 1921 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check14

private theorem through14 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (1153 + j) ^ 2 +
          refinedSplineSample (1153 + j) * refinedSplineSample (1153 + j + 1))) =
      5857204793703036601834 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through13]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row14]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check15 :
    refinedCubicEnergyDiff 15 2049 128 (refinedSplineSample 2177) = 30457668195767859222 := by
  decide_cbv

private theorem row15 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (2049 + j) ^ 2 +
          refinedSplineSample (2049 + j) * refinedSplineSample (2049 + j + 1))) =
      30457668195767859222 :=
  ((refined_cubic_energy_diff_eq 15 2049 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check15

private theorem through15 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (1153 + j) ^ 2 +
          refinedSplineSample (1153 + j) * refinedSplineSample (1153 + j + 1))) =
      5887662461898804461056 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through14]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row15]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_8 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (1153 + j) ^ 2 +
          refinedSplineSample (1153 + j) * refinedSplineSample (1153 + j + 1))) =
      5887662461898804461056 :=
  through15

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
