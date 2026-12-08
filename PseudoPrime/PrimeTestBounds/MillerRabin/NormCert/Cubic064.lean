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
private theorem check64 :
    refinedCubicEnergyDiff 64 8321 128 (refinedSplineSample 8449) = 3982229393661294774109 := by
  decide_cbv

private theorem row64 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (8321 + j) ^ 2 +
          refinedSplineSample (8321 + j) * refinedSplineSample (8321 + j + 1))) =
      3982229393661294774109 :=
  ((refined_cubic_energy_diff_eq 64 8321 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check64

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check65 :
    refinedCubicEnergyDiff 65 8449 128 (refinedSplineSample 8577) = 556040082134672956478 := by
  decide_cbv

private theorem row65 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (8449 + j) ^ 2 +
          refinedSplineSample (8449 + j) * refinedSplineSample (8449 + j + 1))) =
      556040082134672956478 :=
  ((refined_cubic_energy_diff_eq 65 8449 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check65

private theorem through65 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (8321 + j) ^ 2 +
          refinedSplineSample (8321 + j) * refinedSplineSample (8321 + j + 1))) =
      4538269475795967730587 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row64]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row65]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check66 :
    refinedCubicEnergyDiff 66 8577 128 (refinedSplineSample 8705) = 1116464907191507289099 := by
  decide_cbv

private theorem row66 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (8577 + j) ^ 2 +
          refinedSplineSample (8577 + j) * refinedSplineSample (8577 + j + 1))) =
      1116464907191507289099 :=
  ((refined_cubic_energy_diff_eq 66 8577 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check66

private theorem through66 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (8321 + j) ^ 2 +
          refinedSplineSample (8321 + j) * refinedSplineSample (8321 + j + 1))) =
      5654734382987475019686 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through65]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row66]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check67 :
    refinedCubicEnergyDiff 67 8705 128 (refinedSplineSample 8833) = 1454274571505372664349 := by
  decide_cbv

private theorem row67 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (8705 + j) ^ 2 +
          refinedSplineSample (8705 + j) * refinedSplineSample (8705 + j + 1))) =
      1454274571505372664349 :=
  ((refined_cubic_energy_diff_eq 67 8705 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check67

private theorem through67 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (8321 + j) ^ 2 +
          refinedSplineSample (8321 + j) * refinedSplineSample (8321 + j + 1))) =
      7109008954492847684035 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through66]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row67]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check68 :
    refinedCubicEnergyDiff 68 8833 128 (refinedSplineSample 8961) = 4924785970906672451037 := by
  decide_cbv

private theorem row68 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (8833 + j) ^ 2 +
          refinedSplineSample (8833 + j) * refinedSplineSample (8833 + j + 1))) =
      4924785970906672451037 :=
  ((refined_cubic_energy_diff_eq 68 8833 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check68

private theorem through68 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (8321 + j) ^ 2 +
          refinedSplineSample (8321 + j) * refinedSplineSample (8321 + j + 1))) =
      12033794925399520135072 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through67]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row68]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check69 :
    refinedCubicEnergyDiff 69 8961 128 (refinedSplineSample 9089) = 4064931381661700785364 := by
  decide_cbv

private theorem row69 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (8961 + j) ^ 2 +
          refinedSplineSample (8961 + j) * refinedSplineSample (8961 + j + 1))) =
      4064931381661700785364 :=
  ((refined_cubic_energy_diff_eq 69 8961 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check69

private theorem through69 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (8321 + j) ^ 2 +
          refinedSplineSample (8321 + j) * refinedSplineSample (8321 + j + 1))) =
      16098726307061220920436 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through68]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row69]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check70 :
    refinedCubicEnergyDiff 70 9089 128 (refinedSplineSample 9217) = 451141794048617987417 := by
  decide_cbv

private theorem row70 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (9089 + j) ^ 2 +
          refinedSplineSample (9089 + j) * refinedSplineSample (9089 + j + 1))) =
      451141794048617987417 :=
  ((refined_cubic_energy_diff_eq 70 9089 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check70

private theorem through70 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (8321 + j) ^ 2 +
          refinedSplineSample (8321 + j) * refinedSplineSample (8321 + j + 1))) =
      16549868101109838907853 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through69]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row70]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check71 :
    refinedCubicEnergyDiff 71 9217 128 (refinedSplineSample 9345) = 10330038238795827385393 := by
  decide_cbv

private theorem row71 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (9217 + j) ^ 2 +
          refinedSplineSample (9217 + j) * refinedSplineSample (9217 + j + 1))) =
      10330038238795827385393 :=
  ((refined_cubic_energy_diff_eq 71 9217 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check71

private theorem through71 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (8321 + j) ^ 2 +
          refinedSplineSample (8321 + j) * refinedSplineSample (8321 + j + 1))) =
      26879906339905666293246 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through70]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row71]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_64 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (8321 + j) ^ 2 +
          refinedSplineSample (8321 + j) * refinedSplineSample (8321 + j + 1))) =
      26879906339905666293246 :=
  through71

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
