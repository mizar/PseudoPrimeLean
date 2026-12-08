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
private theorem check0 :
    refinedCubicEnergyDiff 0 1 256 (refinedSplineSample 257) = 12807451562653421057832 := by
  decide_cbv

private theorem row0 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (1 + j) ^ 2 +
          refinedSplineSample (1 + j) * refinedSplineSample (1 + j + 1))) =
      12807451562653421057832 :=
  ((refined_cubic_energy_diff_eq 0 1 256 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check0

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check1 :
    refinedCubicEnergyDiff 1 257 128 (refinedSplineSample 385) = 1500155749170122484317 := by
  decide_cbv

private theorem row1 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (257 + j) ^ 2 +
          refinedSplineSample (257 + j) * refinedSplineSample (257 + j + 1))) =
      1500155749170122484317 :=
  ((refined_cubic_energy_diff_eq 1 257 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check1

private theorem through1 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (1 + j) ^ 2 +
          refinedSplineSample (1 + j) * refinedSplineSample (1 + j + 1))) =
      14307607311823543542149 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, row0]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row1]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check2 :
    refinedCubicEnergyDiff 2 385 128 (refinedSplineSample 513) = 2755708070438335960615 := by
  decide_cbv

private theorem row2 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (385 + j) ^ 2 +
          refinedSplineSample (385 + j) * refinedSplineSample (385 + j + 1))) =
      2755708070438335960615 :=
  ((refined_cubic_energy_diff_eq 2 385 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check2

private theorem through2 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (1 + j) ^ 2 +
          refinedSplineSample (1 + j) * refinedSplineSample (1 + j + 1))) =
      17063315382261879502764 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through1]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row2]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check3 :
    refinedCubicEnergyDiff 3 513 128 (refinedSplineSample 641) = 3616076776538848284499 := by
  decide_cbv

private theorem row3 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (513 + j) ^ 2 +
          refinedSplineSample (513 + j) * refinedSplineSample (513 + j + 1))) =
      3616076776538848284499 :=
  ((refined_cubic_energy_diff_eq 3 513 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check3

private theorem through3 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (1 + j) ^ 2 +
          refinedSplineSample (1 + j) * refinedSplineSample (1 + j + 1))) =
      20679392158800727787263 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through2]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row3]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check4 :
    refinedCubicEnergyDiff 4 641 128 (refinedSplineSample 769) = 2451533427150558124872 := by
  decide_cbv

private theorem row4 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (641 + j) ^ 2 +
          refinedSplineSample (641 + j) * refinedSplineSample (641 + j + 1))) =
      2451533427150558124872 :=
  ((refined_cubic_energy_diff_eq 4 641 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check4

private theorem through4 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (1 + j) ^ 2 +
          refinedSplineSample (1 + j) * refinedSplineSample (1 + j + 1))) =
      23130925585951285912135 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through3]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row4]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check5 :
    refinedCubicEnergyDiff 5 769 128 (refinedSplineSample 897) = 911798341571755100532 := by
  decide_cbv

private theorem row5 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (769 + j) ^ 2 +
          refinedSplineSample (769 + j) * refinedSplineSample (769 + j + 1))) =
      911798341571755100532 :=
  ((refined_cubic_energy_diff_eq 5 769 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check5

private theorem through5 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (1 + j) ^ 2 +
          refinedSplineSample (1 + j) * refinedSplineSample (1 + j + 1))) =
      24042723927523041012667 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through4]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row5]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check6 :
    refinedCubicEnergyDiff 6 897 128 (refinedSplineSample 1025) = 95288247945952870790 := by
  decide_cbv

private theorem row6 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (897 + j) ^ 2 +
          refinedSplineSample (897 + j) * refinedSplineSample (897 + j + 1))) =
      95288247945952870790 :=
  ((refined_cubic_energy_diff_eq 6 897 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check6

private theorem through6 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (1 + j) ^ 2 +
          refinedSplineSample (1 + j) * refinedSplineSample (1 + j + 1))) =
      24138012175468993883457 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through5]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row6]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check7 :
    refinedCubicEnergyDiff 7 1025 128 (refinedSplineSample 1153) = 205361214495209535687 := by
  decide_cbv

private theorem row7 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (1025 + j) ^ 2 +
          refinedSplineSample (1025 + j) * refinedSplineSample (1025 + j + 1))) =
      205361214495209535687 :=
  ((refined_cubic_energy_diff_eq 7 1025 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check7

private theorem through7 :
    (∑ j ∈ Finset.range 1152,
        (2 * refinedSplineSample (1 + j) ^ 2 +
          refinedSplineSample (1 + j) * refinedSplineSample (1 + j + 1))) =
      24343373389964203419144 := by
  rw [show (1152 : ℕ) = 1024 + 128 from rfl, Finset.sum_range_add, through6]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row7]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_0 :
    (∑ j ∈ Finset.range 1152,
        (2 * refinedSplineSample (1 + j) ^ 2 +
          refinedSplineSample (1 + j) * refinedSplineSample (1 + j + 1))) =
      24343373389964203419144 :=
  through7

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
