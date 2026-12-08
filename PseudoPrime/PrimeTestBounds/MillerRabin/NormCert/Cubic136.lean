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
private theorem check136 :
    refinedCubicEnergyDiff 136 17537 128 (refinedSplineSample 17665) =
      887751423492853774050580316 := by
  decide_cbv

private theorem row136 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (17537 + j) ^ 2 +
          refinedSplineSample (17537 + j) * refinedSplineSample (17537 + j + 1))) =
      887751423492853774050580316 :=
  ((refined_cubic_energy_diff_eq 136 17537 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check136

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check137 :
    refinedCubicEnergyDiff 137 17665 128 (refinedSplineSample 17793) =
      2224480415237078246084534391 := by
  decide_cbv

private theorem row137 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (17665 + j) ^ 2 +
          refinedSplineSample (17665 + j) * refinedSplineSample (17665 + j + 1))) =
      2224480415237078246084534391 :=
  ((refined_cubic_energy_diff_eq 137 17665 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check137

private theorem through137 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (17537 + j) ^ 2 +
          refinedSplineSample (17537 + j) * refinedSplineSample (17537 + j + 1))) =
      3112231838729932020135114707 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row136]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row137]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check138 :
    refinedCubicEnergyDiff 138 17793 128 (refinedSplineSample 17921) =
      4318630857875471878084898874 := by
  decide_cbv

private theorem row138 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (17793 + j) ^ 2 +
          refinedSplineSample (17793 + j) * refinedSplineSample (17793 + j + 1))) =
      4318630857875471878084898874 :=
  ((refined_cubic_energy_diff_eq 138 17793 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check138

private theorem through138 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (17537 + j) ^ 2 +
          refinedSplineSample (17537 + j) * refinedSplineSample (17537 + j + 1))) =
      7430862696605403898220013581 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through137]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row138]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check139 :
    refinedCubicEnergyDiff 139 17921 128 (refinedSplineSample 18049) =
      7250947331942897930735560573 := by
  decide_cbv

private theorem row139 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (17921 + j) ^ 2 +
          refinedSplineSample (17921 + j) * refinedSplineSample (17921 + j + 1))) =
      7250947331942897930735560573 :=
  ((refined_cubic_energy_diff_eq 139 17921 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check139

private theorem through139 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (17537 + j) ^ 2 +
          refinedSplineSample (17537 + j) * refinedSplineSample (17537 + j + 1))) =
      14681810028548301828955574154 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through138]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row139]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check140 :
    refinedCubicEnergyDiff 140 18049 128 (refinedSplineSample 18177) =
      11058883591696159227510807880 := by
  decide_cbv

private theorem row140 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (18049 + j) ^ 2 +
          refinedSplineSample (18049 + j) * refinedSplineSample (18049 + j + 1))) =
      11058883591696159227510807880 :=
  ((refined_cubic_energy_diff_eq 140 18049 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check140

private theorem through140 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (17537 + j) ^ 2 +
          refinedSplineSample (17537 + j) * refinedSplineSample (17537 + j + 1))) =
      25740693620244461056466382034 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through139]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row140]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check141 :
    refinedCubicEnergyDiff 141 18177 128 (refinedSplineSample 18305) =
      15724908921711833916649039941 := by
  decide_cbv

private theorem row141 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (18177 + j) ^ 2 +
          refinedSplineSample (18177 + j) * refinedSplineSample (18177 + j + 1))) =
      15724908921711833916649039941 :=
  ((refined_cubic_energy_diff_eq 141 18177 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check141

private theorem through141 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (17537 + j) ^ 2 +
          refinedSplineSample (17537 + j) * refinedSplineSample (17537 + j + 1))) =
      41465602541956294973115421975 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through140]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row141]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check142 :
    refinedCubicEnergyDiff 142 18305 128 (refinedSplineSample 18433) =
      21167031251680206145541811036 := by
  decide_cbv

private theorem row142 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (18305 + j) ^ 2 +
          refinedSplineSample (18305 + j) * refinedSplineSample (18305 + j + 1))) =
      21167031251680206145541811036 :=
  ((refined_cubic_energy_diff_eq 142 18305 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check142

private theorem through142 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (17537 + j) ^ 2 +
          refinedSplineSample (17537 + j) * refinedSplineSample (17537 + j + 1))) =
      62632633793636501118657233011 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through141]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row142]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check143 :
    refinedCubicEnergyDiff 143 18433 128 (refinedSplineSample 18561) =
      27234143581362921299513247169 := by
  decide_cbv

private theorem row143 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (18433 + j) ^ 2 +
          refinedSplineSample (18433 + j) * refinedSplineSample (18433 + j + 1))) =
      27234143581362921299513247169 :=
  ((refined_cubic_energy_diff_eq 143 18433 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check143

private theorem through143 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (17537 + j) ^ 2 +
          refinedSplineSample (17537 + j) * refinedSplineSample (17537 + j + 1))) =
      89866777374999422418170480180 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through142]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row143]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_136 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (17537 + j) ^ 2 +
          refinedSplineSample (17537 + j) * refinedSplineSample (17537 + j + 1))) =
      89866777374999422418170480180 :=
  through143

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
