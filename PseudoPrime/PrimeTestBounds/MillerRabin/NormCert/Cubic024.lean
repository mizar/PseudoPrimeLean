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
private theorem check24 :
    refinedCubicEnergyDiff 24 3201 128 (refinedSplineSample 3329) = 68900106184467523467 := by
  decide_cbv

private theorem row24 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (3201 + j) ^ 2 +
          refinedSplineSample (3201 + j) * refinedSplineSample (3201 + j + 1))) =
      68900106184467523467 :=
  ((refined_cubic_energy_diff_eq 24 3201 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check24

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check25 :
    refinedCubicEnergyDiff 25 3329 128 (refinedSplineSample 3457) = 9694021696506282443 := by
  decide_cbv

private theorem row25 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (3329 + j) ^ 2 +
          refinedSplineSample (3329 + j) * refinedSplineSample (3329 + j + 1))) =
      9694021696506282443 :=
  ((refined_cubic_energy_diff_eq 25 3329 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check25

private theorem through25 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (3201 + j) ^ 2 +
          refinedSplineSample (3201 + j) * refinedSplineSample (3201 + j + 1))) =
      78594127880973805910 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row24]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row25]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check26 :
    refinedCubicEnergyDiff 26 3457 128 (refinedSplineSample 3585) = 148864787498663623728 := by
  decide_cbv

private theorem row26 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (3457 + j) ^ 2 +
          refinedSplineSample (3457 + j) * refinedSplineSample (3457 + j + 1))) =
      148864787498663623728 :=
  ((refined_cubic_energy_diff_eq 26 3457 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check26

private theorem through26 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (3201 + j) ^ 2 +
          refinedSplineSample (3201 + j) * refinedSplineSample (3201 + j + 1))) =
      227458915379637429638 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through25]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row26]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check27 :
    refinedCubicEnergyDiff 27 3585 128 (refinedSplineSample 3713) = 565353484993653204880 := by
  decide_cbv

private theorem row27 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (3585 + j) ^ 2 +
          refinedSplineSample (3585 + j) * refinedSplineSample (3585 + j + 1))) =
      565353484993653204880 :=
  ((refined_cubic_energy_diff_eq 27 3585 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check27

private theorem through27 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (3201 + j) ^ 2 +
          refinedSplineSample (3201 + j) * refinedSplineSample (3201 + j + 1))) =
      792812400373290634518 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through26]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row27]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check28 :
    refinedCubicEnergyDiff 28 3713 128 (refinedSplineSample 3841) = 1205205888626595850256 := by
  decide_cbv

private theorem row28 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (3713 + j) ^ 2 +
          refinedSplineSample (3713 + j) * refinedSplineSample (3713 + j + 1))) =
      1205205888626595850256 :=
  ((refined_cubic_energy_diff_eq 28 3713 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check28

private theorem through28 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (3201 + j) ^ 2 +
          refinedSplineSample (3201 + j) * refinedSplineSample (3201 + j + 1))) =
      1998018288999886484774 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through27]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row28]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check29 :
    refinedCubicEnergyDiff 29 3841 128 (refinedSplineSample 3969) = 1734641267947299720561 := by
  decide_cbv

private theorem row29 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (3841 + j) ^ 2 +
          refinedSplineSample (3841 + j) * refinedSplineSample (3841 + j + 1))) =
      1734641267947299720561 :=
  ((refined_cubic_energy_diff_eq 29 3841 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check29

private theorem through29 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (3201 + j) ^ 2 +
          refinedSplineSample (3201 + j) * refinedSplineSample (3201 + j + 1))) =
      3732659556947186205335 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through28]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row29]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check30 :
    refinedCubicEnergyDiff 30 3969 128 (refinedSplineSample 4097) = 1972879285043752105984 := by
  decide_cbv

private theorem row30 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (3969 + j) ^ 2 +
          refinedSplineSample (3969 + j) * refinedSplineSample (3969 + j + 1))) =
      1972879285043752105984 :=
  ((refined_cubic_energy_diff_eq 30 3969 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check30

private theorem through30 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (3201 + j) ^ 2 +
          refinedSplineSample (3201 + j) * refinedSplineSample (3201 + j + 1))) =
      5705538841990938311319 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through29]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row30]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check31 :
    refinedCubicEnergyDiff 31 4097 128 (refinedSplineSample 4225) = 1956779902052452921107 := by
  decide_cbv

private theorem row31 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (4097 + j) ^ 2 +
          refinedSplineSample (4097 + j) * refinedSplineSample (4097 + j + 1))) =
      1956779902052452921107 :=
  ((refined_cubic_energy_diff_eq 31 4097 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check31

private theorem through31 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (3201 + j) ^ 2 +
          refinedSplineSample (3201 + j) * refinedSplineSample (3201 + j + 1))) =
      7662318744043391232426 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through30]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row31]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_24 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (3201 + j) ^ 2 +
          refinedSplineSample (3201 + j) * refinedSplineSample (3201 + j + 1))) =
      7662318744043391232426 :=
  through31

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
