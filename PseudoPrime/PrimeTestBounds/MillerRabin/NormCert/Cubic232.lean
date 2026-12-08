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
private theorem check232 :
    refinedCubicEnergyDiff 232 29825 128 (refinedSplineSample 29953) =
      172487054935604625858308479244568 := by
  decide_cbv

private theorem row232 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (29825 + j) ^ 2 +
          refinedSplineSample (29825 + j) * refinedSplineSample (29825 + j + 1))) =
      172487054935604625858308479244568 :=
  ((refined_cubic_energy_diff_eq 232 29825 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check232

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check233 :
    refinedCubicEnergyDiff 233 29953 128 (refinedSplineSample 30081) =
      176838094987322033528503035163506 := by
  decide_cbv

private theorem row233 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (29953 + j) ^ 2 +
          refinedSplineSample (29953 + j) * refinedSplineSample (29953 + j + 1))) =
      176838094987322033528503035163506 :=
  ((refined_cubic_energy_diff_eq 233 29953 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check233

private theorem through233 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (29825 + j) ^ 2 +
          refinedSplineSample (29825 + j) * refinedSplineSample (29825 + j + 1))) =
      349325149922926659386811514408074 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row232]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row233]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check234 :
    refinedCubicEnergyDiff 234 30081 128 (refinedSplineSample 30209) =
      181199424180036037817544604538497 := by
  decide_cbv

private theorem row234 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (30081 + j) ^ 2 +
          refinedSplineSample (30081 + j) * refinedSplineSample (30081 + j + 1))) =
      181199424180036037817544604538497 :=
  ((refined_cubic_energy_diff_eq 234 30081 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check234

private theorem through234 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (29825 + j) ^ 2 +
          refinedSplineSample (29825 + j) * refinedSplineSample (29825 + j + 1))) =
      530524574102962697204356118946571 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through233]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row234]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check235 :
    refinedCubicEnergyDiff 235 30209 128 (refinedSplineSample 30337) =
      185568287661799970481167645181954 := by
  decide_cbv

private theorem row235 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (30209 + j) ^ 2 +
          refinedSplineSample (30209 + j) * refinedSplineSample (30209 + j + 1))) =
      185568287661799970481167645181954 :=
  ((refined_cubic_energy_diff_eq 235 30209 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check235

private theorem through235 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (29825 + j) ^ 2 +
          refinedSplineSample (29825 + j) * refinedSplineSample (29825 + j + 1))) =
      716092861764762667685523764128525 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through234]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row235]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check236 :
    refinedCubicEnergyDiff 236 30337 128 (refinedSplineSample 30465) =
      189941895902569348909825402478686 := by
  decide_cbv

private theorem row236 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (30337 + j) ^ 2 +
          refinedSplineSample (30337 + j) * refinedSplineSample (30337 + j + 1))) =
      189941895902569348909825402478686 :=
  ((refined_cubic_energy_diff_eq 236 30337 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check236

private theorem through236 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (29825 + j) ^ 2 +
          refinedSplineSample (29825 + j) * refinedSplineSample (29825 + j + 1))) =
      906034757667332016595349166607211 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through235]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row236]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check237 :
    refinedCubicEnergyDiff 237 30465 128 (refinedSplineSample 30593) =
      194317412177816264844281005251426 := by
  decide_cbv

private theorem row237 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (30465 + j) ^ 2 +
          refinedSplineSample (30465 + j) * refinedSplineSample (30465 + j + 1))) =
      194317412177816264844281005251426 :=
  ((refined_cubic_energy_diff_eq 237 30465 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check237

private theorem through237 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (29825 + j) ^ 2 +
          refinedSplineSample (29825 + j) * refinedSplineSample (29825 + j + 1))) =
      1100352169845148281439630171858637 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through236]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row237]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check238 :
    refinedCubicEnergyDiff 238 30593 128 (refinedSplineSample 30721) =
      198691987895476090920968710863485 := by
  decide_cbv

private theorem row238 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (30593 + j) ^ 2 +
          refinedSplineSample (30593 + j) * refinedSplineSample (30593 + j + 1))) =
      198691987895476090920968710863485 :=
  ((refined_cubic_energy_diff_eq 238 30593 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check238

private theorem through238 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (29825 + j) ^ 2 +
          refinedSplineSample (29825 + j) * refinedSplineSample (29825 + j + 1))) =
      1299044157740624372360598882722122 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through237]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row238]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check239 :
    refinedCubicEnergyDiff 239 30721 128 (refinedSplineSample 30849) =
      203062948038321278024985767028426 := by
  decide_cbv

private theorem row239 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (30721 + j) ^ 2 +
          refinedSplineSample (30721 + j) * refinedSplineSample (30721 + j + 1))) =
      203062948038321278024985767028426 :=
  ((refined_cubic_energy_diff_eq 239 30721 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check239

private theorem through239 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (29825 + j) ^ 2 +
          refinedSplineSample (29825 + j) * refinedSplineSample (29825 + j + 1))) =
      1502107105778945650385584649750548 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through238]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row239]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_232 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (29825 + j) ^ 2 +
          refinedSplineSample (29825 + j) * refinedSplineSample (29825 + j + 1))) =
      1502107105778945650385584649750548 :=
  through239

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
