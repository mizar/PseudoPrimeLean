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
private theorem check352 :
    refinedCubicEnergyDiff 352 45185 128 (refinedSplineSample 45313) =
      286808651525221533028807545422390 := by
  decide_cbv

private theorem row352 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (45185 + j) ^ 2 +
          refinedSplineSample (45185 + j) * refinedSplineSample (45185 + j + 1))) =
      286808651525221533028807545422390 :=
  ((refined_cubic_energy_diff_eq 352 45185 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check352

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check353 :
    refinedCubicEnergyDiff 353 45313 128 (refinedSplineSample 45441) =
      283401638087778731130762760650441 := by
  decide_cbv

private theorem row353 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (45313 + j) ^ 2 +
          refinedSplineSample (45313 + j) * refinedSplineSample (45313 + j + 1))) =
      283401638087778731130762760650441 :=
  ((refined_cubic_energy_diff_eq 353 45313 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check353

private theorem through353 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (45185 + j) ^ 2 +
          refinedSplineSample (45185 + j) * refinedSplineSample (45185 + j + 1))) =
      570210289613000264159570306072831 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row352]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row353]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check354 :
    refinedCubicEnergyDiff 354 45441 128 (refinedSplineSample 45569) =
      279997194364497488755625137890550 := by
  decide_cbv

private theorem row354 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (45441 + j) ^ 2 +
          refinedSplineSample (45441 + j) * refinedSplineSample (45441 + j + 1))) =
      279997194364497488755625137890550 :=
  ((refined_cubic_energy_diff_eq 354 45441 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check354

private theorem through354 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (45185 + j) ^ 2 +
          refinedSplineSample (45185 + j) * refinedSplineSample (45185 + j + 1))) =
      850207483977497752915195443963381 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through353]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row354]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check355 :
    refinedCubicEnergyDiff 355 45569 128 (refinedSplineSample 45697) =
      276599079823021369957571040687609 := by
  decide_cbv

private theorem row355 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (45569 + j) ^ 2 +
          refinedSplineSample (45569 + j) * refinedSplineSample (45569 + j + 1))) =
      276599079823021369957571040687609 :=
  ((refined_cubic_energy_diff_eq 355 45569 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check355

private theorem through355 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (45185 + j) ^ 2 +
          refinedSplineSample (45185 + j) * refinedSplineSample (45185 + j + 1))) =
      1126806563800519122872766484650990 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through354]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row355]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check356 :
    refinedCubicEnergyDiff 356 45697 128 (refinedSplineSample 45825) =
      273210921590987514159799939367312 := by
  decide_cbv

private theorem row356 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (45697 + j) ^ 2 +
          refinedSplineSample (45697 + j) * refinedSplineSample (45697 + j + 1))) =
      273210921590987514159799939367312 :=
  ((refined_cubic_energy_diff_eq 356 45697 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check356

private theorem through356 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (45185 + j) ^ 2 +
          refinedSplineSample (45185 + j) * refinedSplineSample (45185 + j + 1))) =
      1400017485391506637032566424018302 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through355]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row356]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check357 :
    refinedCubicEnergyDiff 357 45825 128 (refinedSplineSample 45953) =
      269836208591745124853156749325506 := by
  decide_cbv

private theorem row357 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (45825 + j) ^ 2 +
          refinedSplineSample (45825 + j) * refinedSplineSample (45825 + j + 1))) =
      269836208591745124853156749325506 :=
  ((refined_cubic_energy_diff_eq 357 45825 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check357

private theorem through357 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (45185 + j) ^ 2 +
          refinedSplineSample (45185 + j) * refinedSplineSample (45185 + j + 1))) =
      1669853693983251761885723173343808 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through356]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row357]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check358 :
    refinedCubicEnergyDiff 358 45953 128 (refinedSplineSample 46081) =
      266478280668461025317956615403759 := by
  decide_cbv

private theorem row358 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (45953 + j) ^ 2 +
          refinedSplineSample (45953 + j) * refinedSplineSample (45953 + j + 1))) =
      266478280668461025317956615403759 :=
  ((refined_cubic_energy_diff_eq 358 45953 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check358

private theorem through358 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (45185 + j) ^ 2 +
          refinedSplineSample (45185 + j) * refinedSplineSample (45185 + j + 1))) =
      1936331974651712787203679788747567 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through357]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row358]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check359 :
    refinedCubicEnergyDiff 359 46081 128 (refinedSplineSample 46209) =
      263140310145656826229863487322848 := by
  decide_cbv

private theorem row359 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (46081 + j) ^ 2 +
          refinedSplineSample (46081 + j) * refinedSplineSample (46081 + j + 1))) =
      263140310145656826229863487322848 :=
  ((refined_cubic_energy_diff_eq 359 46081 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check359

private theorem through359 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (45185 + j) ^ 2 +
          refinedSplineSample (45185 + j) * refinedSplineSample (45185 + j + 1))) =
      2199472284797369613433543276070415 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through358]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row359]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_352 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (45185 + j) ^ 2 +
          refinedSplineSample (45185 + j) * refinedSplineSample (45185 + j + 1))) =
      2199472284797369613433543276070415 :=
  through359

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
