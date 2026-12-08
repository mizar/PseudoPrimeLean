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
private theorem check72 :
    refinedCubicEnergyDiff 72 9345 128 (refinedSplineSample 9473) = 51700863919587865706328 := by
  decide_cbv

private theorem row72 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (9345 + j) ^ 2 +
          refinedSplineSample (9345 + j) * refinedSplineSample (9345 + j + 1))) =
      51700863919587865706328 :=
  ((refined_cubic_energy_diff_eq 72 9345 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check72

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check73 :
    refinedCubicEnergyDiff 73 9473 128 (refinedSplineSample 9601) = 131593166399170680136959 := by
  decide_cbv

private theorem row73 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (9473 + j) ^ 2 +
          refinedSplineSample (9473 + j) * refinedSplineSample (9473 + j + 1))) =
      131593166399170680136959 :=
  ((refined_cubic_energy_diff_eq 73 9473 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check73

private theorem through73 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (9345 + j) ^ 2 +
          refinedSplineSample (9345 + j) * refinedSplineSample (9345 + j + 1))) =
      183294030318758545843287 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row72]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row73]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check74 :
    refinedCubicEnergyDiff 74 9601 128 (refinedSplineSample 9729) = 238205346242873326769016 := by
  decide_cbv

private theorem row74 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (9601 + j) ^ 2 +
          refinedSplineSample (9601 + j) * refinedSplineSample (9601 + j + 1))) =
      238205346242873326769016 :=
  ((refined_cubic_energy_diff_eq 74 9601 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check74

private theorem through74 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (9345 + j) ^ 2 +
          refinedSplineSample (9345 + j) * refinedSplineSample (9345 + j + 1))) =
      421499376561631872612303 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through73]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row74]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check75 :
    refinedCubicEnergyDiff 75 9729 128 (refinedSplineSample 9857) = 355048414046820133487904 := by
  decide_cbv

private theorem row75 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (9729 + j) ^ 2 +
          refinedSplineSample (9729 + j) * refinedSplineSample (9729 + j + 1))) =
      355048414046820133487904 :=
  ((refined_cubic_energy_diff_eq 75 9729 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check75

private theorem through75 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (9345 + j) ^ 2 +
          refinedSplineSample (9345 + j) * refinedSplineSample (9345 + j + 1))) =
      776547790608452006100207 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through74]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row75]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check76 :
    refinedCubicEnergyDiff 76 9857 128 (refinedSplineSample 9985) = 459742072301620653642140 := by
  decide_cbv

private theorem row76 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (9857 + j) ^ 2 +
          refinedSplineSample (9857 + j) * refinedSplineSample (9857 + j + 1))) =
      459742072301620653642140 :=
  ((refined_cubic_energy_diff_eq 76 9857 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check76

private theorem through76 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (9345 + j) ^ 2 +
          refinedSplineSample (9345 + j) * refinedSplineSample (9345 + j + 1))) =
      1236289862910072659742347 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through75]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row76]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check77 :
    refinedCubicEnergyDiff 77 9985 128 (refinedSplineSample 10113) = 521153327352609353878273 := by
  decide_cbv

private theorem row77 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (9985 + j) ^ 2 +
          refinedSplineSample (9985 + j) * refinedSplineSample (9985 + j + 1))) =
      521153327352609353878273 :=
  ((refined_cubic_energy_diff_eq 77 9985 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check77

private theorem through77 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (9345 + j) ^ 2 +
          refinedSplineSample (9345 + j) * refinedSplineSample (9345 + j + 1))) =
      1757443190262682013620620 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through76]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row77]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check78 :
    refinedCubicEnergyDiff 78 10113 128 (refinedSplineSample 10241) = 515959827099696085674508 := by
  decide_cbv

private theorem row78 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (10113 + j) ^ 2 +
          refinedSplineSample (10113 + j) * refinedSplineSample (10113 + j + 1))) =
      515959827099696085674508 :=
  ((refined_cubic_energy_diff_eq 78 10113 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check78

private theorem through78 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (9345 + j) ^ 2 +
          refinedSplineSample (9345 + j) * refinedSplineSample (9345 + j + 1))) =
      2273403017362378099295128 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through77]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row78]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check79 :
    refinedCubicEnergyDiff 79 10241 128 (refinedSplineSample 10369) = 445775769147119288958536 := by
  decide_cbv

private theorem row79 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (10241 + j) ^ 2 +
          refinedSplineSample (10241 + j) * refinedSplineSample (10241 + j + 1))) =
      445775769147119288958536 :=
  ((refined_cubic_energy_diff_eq 79 10241 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check79

private theorem through79 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (9345 + j) ^ 2 +
          refinedSplineSample (9345 + j) * refinedSplineSample (9345 + j + 1))) =
      2719178786509497388253664 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through78]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row79]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_72 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (9345 + j) ^ 2 +
          refinedSplineSample (9345 + j) * refinedSplineSample (9345 + j + 1))) =
      2719178786509497388253664 :=
  through79

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
