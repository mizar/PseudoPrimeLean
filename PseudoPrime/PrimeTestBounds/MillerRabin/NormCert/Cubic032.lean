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
private theorem check32 :
    refinedCubicEnergyDiff 32 4225 128 (refinedSplineSample 4353) = 1556031165061693962525 := by
  decide_cbv

private theorem row32 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (4225 + j) ^ 2 +
          refinedSplineSample (4225 + j) * refinedSplineSample (4225 + j + 1))) =
      1556031165061693962525 :=
  ((refined_cubic_energy_diff_eq 32 4225 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check32

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check33 :
    refinedCubicEnergyDiff 33 4353 128 (refinedSplineSample 4481) = 782239633997397236572 := by
  decide_cbv

private theorem row33 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (4353 + j) ^ 2 +
          refinedSplineSample (4353 + j) * refinedSplineSample (4353 + j + 1))) =
      782239633997397236572 :=
  ((refined_cubic_energy_diff_eq 33 4353 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check33

private theorem through33 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (4225 + j) ^ 2 +
          refinedSplineSample (4225 + j) * refinedSplineSample (4225 + j + 1))) =
      2338270799059091199097 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row32]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row33]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check34 :
    refinedCubicEnergyDiff 34 4481 128 (refinedSplineSample 4609) = 126283840027145455262 := by
  decide_cbv

private theorem row34 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (4481 + j) ^ 2 +
          refinedSplineSample (4481 + j) * refinedSplineSample (4481 + j + 1))) =
      126283840027145455262 :=
  ((refined_cubic_energy_diff_eq 34 4481 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check34

private theorem through34 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (4225 + j) ^ 2 +
          refinedSplineSample (4225 + j) * refinedSplineSample (4225 + j + 1))) =
      2464554639086236654359 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through33]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row34]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check35 :
    refinedCubicEnergyDiff 35 4609 128 (refinedSplineSample 4737) = 176916424482330027738 := by
  decide_cbv

private theorem row35 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (4609 + j) ^ 2 +
          refinedSplineSample (4609 + j) * refinedSplineSample (4609 + j + 1))) =
      176916424482330027738 :=
  ((refined_cubic_energy_diff_eq 35 4609 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check35

private theorem through35 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (4225 + j) ^ 2 +
          refinedSplineSample (4225 + j) * refinedSplineSample (4225 + j + 1))) =
      2641471063568566682097 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through34]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row35]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check36 :
    refinedCubicEnergyDiff 36 4737 128 (refinedSplineSample 4865) = 1121166241166750524674 := by
  decide_cbv

private theorem row36 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (4737 + j) ^ 2 +
          refinedSplineSample (4737 + j) * refinedSplineSample (4737 + j + 1))) =
      1121166241166750524674 :=
  ((refined_cubic_energy_diff_eq 36 4737 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check36

private theorem through36 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (4225 + j) ^ 2 +
          refinedSplineSample (4225 + j) * refinedSplineSample (4225 + j + 1))) =
      3762637304735317206771 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through35]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row36]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check37 :
    refinedCubicEnergyDiff 37 4865 128 (refinedSplineSample 4993) = 2653092302132335003293 := by
  decide_cbv

private theorem row37 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (4865 + j) ^ 2 +
          refinedSplineSample (4865 + j) * refinedSplineSample (4865 + j + 1))) =
      2653092302132335003293 :=
  ((refined_cubic_energy_diff_eq 37 4865 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check37

private theorem through37 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (4225 + j) ^ 2 +
          refinedSplineSample (4225 + j) * refinedSplineSample (4225 + j + 1))) =
      6415729606867652210064 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through36]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row37]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check38 :
    refinedCubicEnergyDiff 38 4993 128 (refinedSplineSample 5121) = 4274351181900145111688 := by
  decide_cbv

private theorem row38 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (4993 + j) ^ 2 +
          refinedSplineSample (4993 + j) * refinedSplineSample (4993 + j + 1))) =
      4274351181900145111688 :=
  ((refined_cubic_energy_diff_eq 38 4993 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check38

private theorem through38 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (4225 + j) ^ 2 +
          refinedSplineSample (4225 + j) * refinedSplineSample (4225 + j + 1))) =
      10690080788767797321752 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through37]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row38]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check39 :
    refinedCubicEnergyDiff 39 5121 128 (refinedSplineSample 5249) = 5450377230678198225157 := by
  decide_cbv

private theorem row39 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (5121 + j) ^ 2 +
          refinedSplineSample (5121 + j) * refinedSplineSample (5121 + j + 1))) =
      5450377230678198225157 :=
  ((refined_cubic_energy_diff_eq 39 5121 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check39

private theorem through39 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (4225 + j) ^ 2 +
          refinedSplineSample (4225 + j) * refinedSplineSample (4225 + j + 1))) =
      16140458019445995546909 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through38]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row39]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_32 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (4225 + j) ^ 2 +
          refinedSplineSample (4225 + j) * refinedSplineSample (4225 + j + 1))) =
      16140458019445995546909 :=
  through39

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
