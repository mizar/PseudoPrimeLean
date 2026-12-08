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
private theorem check456 :
    refinedCubicEnergyDiff 456 58497 128 (refinedSplineSample 58625) =
      77871172369950705715963030207780 := by
  decide_cbv

private theorem row456 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (58497 + j) ^ 2 +
          refinedSplineSample (58497 + j) * refinedSplineSample (58497 + j + 1))) =
      77871172369950705715963030207780 :=
  ((refined_cubic_energy_diff_eq 456 58497 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check456

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check457 :
    refinedCubicEnergyDiff 457 58625 128 (refinedSplineSample 58753) =
      76903893893842964372335779648874 := by
  decide_cbv

private theorem row457 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (58625 + j) ^ 2 +
          refinedSplineSample (58625 + j) * refinedSplineSample (58625 + j + 1))) =
      76903893893842964372335779648874 :=
  ((refined_cubic_energy_diff_eq 457 58625 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check457

private theorem through457 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (58497 + j) ^ 2 +
          refinedSplineSample (58497 + j) * refinedSplineSample (58497 + j + 1))) =
      154775066263793670088298809856654 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row456]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row457]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check458 :
    refinedCubicEnergyDiff 458 58753 128 (refinedSplineSample 58881) =
      75948616314776711656995135034963 := by
  decide_cbv

private theorem row458 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (58753 + j) ^ 2 +
          refinedSplineSample (58753 + j) * refinedSplineSample (58753 + j + 1))) =
      75948616314776711656995135034963 :=
  ((refined_cubic_energy_diff_eq 458 58753 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check458

private theorem through458 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (58497 + j) ^ 2 +
          refinedSplineSample (58497 + j) * refinedSplineSample (58497 + j + 1))) =
      230723682578570381745293944891617 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through457]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row458]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check459 :
    refinedCubicEnergyDiff 459 58881 128 (refinedSplineSample 59009) =
      75005190647410309681678948447728 := by
  decide_cbv

private theorem row459 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (58881 + j) ^ 2 +
          refinedSplineSample (58881 + j) * refinedSplineSample (58881 + j + 1))) =
      75005190647410309681678948447728 :=
  ((refined_cubic_energy_diff_eq 459 58881 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check459

private theorem through459 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (58497 + j) ^ 2 +
          refinedSplineSample (58497 + j) * refinedSplineSample (58497 + j + 1))) =
      305728873225980691426972893339345 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through458]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row459]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check460 :
    refinedCubicEnergyDiff 460 59009 128 (refinedSplineSample 59137) =
      74073472363228276066661092371655 := by
  decide_cbv

private theorem row460 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (59009 + j) ^ 2 +
          refinedSplineSample (59009 + j) * refinedSplineSample (59009 + j + 1))) =
      74073472363228276066661092371655 :=
  ((refined_cubic_energy_diff_eq 460 59009 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check460

private theorem through460 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (58497 + j) ^ 2 +
          refinedSplineSample (58497 + j) * refinedSplineSample (58497 + j + 1))) =
      379802345589208967493633985711000 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through459]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row460]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check461 :
    refinedCubicEnergyDiff 461 59137 128 (refinedSplineSample 59265) =
      73153320980299766476174487291673 := by
  decide_cbv

private theorem row461 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (59137 + j) ^ 2 +
          refinedSplineSample (59137 + j) * refinedSplineSample (59137 + j + 1))) =
      73153320980299766476174487291673 :=
  ((refined_cubic_energy_diff_eq 461 59137 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check461

private theorem through461 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (58497 + j) ^ 2 +
          refinedSplineSample (58497 + j) * refinedSplineSample (58497 + j + 1))) =
      452955666569508733969808473002673 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through460]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row461]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check462 :
    refinedCubicEnergyDiff 462 59265 128 (refinedSplineSample 59393) =
      72244598097177516322682829829369 := by
  decide_cbv

private theorem row462 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (59265 + j) ^ 2 +
          refinedSplineSample (59265 + j) * refinedSplineSample (59265 + j + 1))) =
      72244598097177516322682829829369 :=
  ((refined_cubic_energy_diff_eq 462 59265 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check462

private theorem through462 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (58497 + j) ^ 2 +
          refinedSplineSample (58497 + j) * refinedSplineSample (58497 + j + 1))) =
      525200264666686250292491302832042 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through461]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row462]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check463 :
    refinedCubicEnergyDiff 463 59393 128 (refinedSplineSample 59521) =
      71347162239160995203643884727360 := by
  decide_cbv

private theorem row463 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (59393 + j) ^ 2 +
          refinedSplineSample (59393 + j) * refinedSplineSample (59393 + j + 1))) =
      71347162239160995203643884727360 :=
  ((refined_cubic_energy_diff_eq 463 59393 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check463

private theorem through463 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (58497 + j) ^ 2 +
          refinedSplineSample (58497 + j) * refinedSplineSample (58497 + j + 1))) =
      596547426905847245496135187559402 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through462]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row463]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_456 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (58497 + j) ^ 2 +
          refinedSplineSample (58497 + j) * refinedSplineSample (58497 + j + 1))) =
      596547426905847245496135187559402 :=
  through463

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
