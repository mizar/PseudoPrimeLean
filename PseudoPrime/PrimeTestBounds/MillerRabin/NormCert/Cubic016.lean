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
private theorem check16 :
    refinedCubicEnergyDiff 16 2177 128 (refinedSplineSample 2305) = 181749732859888458375 := by
  decide_cbv

private theorem row16 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (2177 + j) ^ 2 +
          refinedSplineSample (2177 + j) * refinedSplineSample (2177 + j + 1))) =
      181749732859888458375 :=
  ((refined_cubic_energy_diff_eq 16 2177 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check16

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check17 :
    refinedCubicEnergyDiff 17 2305 128 (refinedSplineSample 2433) = 380356255559872642959 := by
  decide_cbv

private theorem row17 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (2305 + j) ^ 2 +
          refinedSplineSample (2305 + j) * refinedSplineSample (2305 + j + 1))) =
      380356255559872642959 :=
  ((refined_cubic_energy_diff_eq 17 2305 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check17

private theorem through17 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (2177 + j) ^ 2 +
          refinedSplineSample (2177 + j) * refinedSplineSample (2177 + j + 1))) =
      562105988419761101334 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row16]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row17]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check18 :
    refinedCubicEnergyDiff 18 2433 128 (refinedSplineSample 2561) = 566384187021715630039 := by
  decide_cbv

private theorem row18 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (2433 + j) ^ 2 +
          refinedSplineSample (2433 + j) * refinedSplineSample (2433 + j + 1))) =
      566384187021715630039 :=
  ((refined_cubic_energy_diff_eq 18 2433 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check18

private theorem through18 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (2177 + j) ^ 2 +
          refinedSplineSample (2177 + j) * refinedSplineSample (2177 + j + 1))) =
      1128490175441476731373 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through17]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row18]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check19 :
    refinedCubicEnergyDiff 19 2561 128 (refinedSplineSample 2689) = 735453156008917230395 := by
  decide_cbv

private theorem row19 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (2561 + j) ^ 2 +
          refinedSplineSample (2561 + j) * refinedSplineSample (2561 + j + 1))) =
      735453156008917230395 :=
  ((refined_cubic_energy_diff_eq 19 2561 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check19

private theorem through19 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (2177 + j) ^ 2 +
          refinedSplineSample (2177 + j) * refinedSplineSample (2177 + j + 1))) =
      1863943331450393961768 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through18]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row19]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check20 :
    refinedCubicEnergyDiff 20 2689 128 (refinedSplineSample 2817) = 800833553238481762269 := by
  decide_cbv

private theorem row20 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (2689 + j) ^ 2 +
          refinedSplineSample (2689 + j) * refinedSplineSample (2689 + j + 1))) =
      800833553238481762269 :=
  ((refined_cubic_energy_diff_eq 20 2689 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check20

private theorem through20 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (2177 + j) ^ 2 +
          refinedSplineSample (2177 + j) * refinedSplineSample (2177 + j + 1))) =
      2664776884688875724037 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through19]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row20]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check21 :
    refinedCubicEnergyDiff 21 2817 128 (refinedSplineSample 2945) = 687870106340387655063 := by
  decide_cbv

private theorem row21 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (2817 + j) ^ 2 +
          refinedSplineSample (2817 + j) * refinedSplineSample (2817 + j + 1))) =
      687870106340387655063 :=
  ((refined_cubic_energy_diff_eq 21 2817 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check21

private theorem through21 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (2177 + j) ^ 2 +
          refinedSplineSample (2177 + j) * refinedSplineSample (2177 + j + 1))) =
      3352646991029263379100 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through20]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row21]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check22 :
    refinedCubicEnergyDiff 22 2945 128 (refinedSplineSample 3073) = 452670780306716917190 := by
  decide_cbv

private theorem row22 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (2945 + j) ^ 2 +
          refinedSplineSample (2945 + j) * refinedSplineSample (2945 + j + 1))) =
      452670780306716917190 :=
  ((refined_cubic_energy_diff_eq 22 2945 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check22

private theorem through22 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (2177 + j) ^ 2 +
          refinedSplineSample (2177 + j) * refinedSplineSample (2177 + j + 1))) =
      3805317771335980296290 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through21]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row22]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check23 :
    refinedCubicEnergyDiff 23 3073 128 (refinedSplineSample 3201) = 233291313535231256459 := by
  decide_cbv

private theorem row23 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (3073 + j) ^ 2 +
          refinedSplineSample (3073 + j) * refinedSplineSample (3073 + j + 1))) =
      233291313535231256459 :=
  ((refined_cubic_energy_diff_eq 23 3073 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check23

private theorem through23 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (2177 + j) ^ 2 +
          refinedSplineSample (2177 + j) * refinedSplineSample (2177 + j + 1))) =
      4038609084871211552749 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through22]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row23]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_16 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (2177 + j) ^ 2 +
          refinedSplineSample (2177 + j) * refinedSplineSample (2177 + j + 1))) =
      4038609084871211552749 :=
  through23

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
