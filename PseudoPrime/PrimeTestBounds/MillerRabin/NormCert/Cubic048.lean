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
private theorem check48 :
    refinedCubicEnergyDiff 48 6273 128 (refinedSplineSample 6401) = 2894375927698420331869 := by
  decide_cbv

private theorem row48 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (6273 + j) ^ 2 +
          refinedSplineSample (6273 + j) * refinedSplineSample (6273 + j + 1))) =
      2894375927698420331869 :=
  ((refined_cubic_energy_diff_eq 48 6273 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check48

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check49 :
    refinedCubicEnergyDiff 49 6401 128 (refinedSplineSample 6529) = 2938240834327059868308 := by
  decide_cbv

private theorem row49 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (6401 + j) ^ 2 +
          refinedSplineSample (6401 + j) * refinedSplineSample (6401 + j + 1))) =
      2938240834327059868308 :=
  ((refined_cubic_energy_diff_eq 49 6401 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check49

private theorem through49 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (6273 + j) ^ 2 +
          refinedSplineSample (6273 + j) * refinedSplineSample (6273 + j + 1))) =
      5832616762025480200177 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row48]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row49]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check50 :
    refinedCubicEnergyDiff 50 6529 128 (refinedSplineSample 6657) = 2252762029967701990308 := by
  decide_cbv

private theorem row50 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (6529 + j) ^ 2 +
          refinedSplineSample (6529 + j) * refinedSplineSample (6529 + j + 1))) =
      2252762029967701990308 :=
  ((refined_cubic_energy_diff_eq 50 6529 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check50

private theorem through50 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (6273 + j) ^ 2 +
          refinedSplineSample (6273 + j) * refinedSplineSample (6273 + j + 1))) =
      8085378791993182190485 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through49]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row50]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check51 :
    refinedCubicEnergyDiff 51 6657 128 (refinedSplineSample 6785) = 1138160110037262328873 := by
  decide_cbv

private theorem row51 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (6657 + j) ^ 2 +
          refinedSplineSample (6657 + j) * refinedSplineSample (6657 + j + 1))) =
      1138160110037262328873 :=
  ((refined_cubic_energy_diff_eq 51 6657 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check51

private theorem through51 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (6273 + j) ^ 2 +
          refinedSplineSample (6273 + j) * refinedSplineSample (6273 + j + 1))) =
      9223538902030444519358 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through50]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row51]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check52 :
    refinedCubicEnergyDiff 52 6785 128 (refinedSplineSample 6913) = 221610828037384863706 := by
  decide_cbv

private theorem row52 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (6785 + j) ^ 2 +
          refinedSplineSample (6785 + j) * refinedSplineSample (6785 + j + 1))) =
      221610828037384863706 :=
  ((refined_cubic_energy_diff_eq 52 6785 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check52

private theorem through52 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (6273 + j) ^ 2 +
          refinedSplineSample (6273 + j) * refinedSplineSample (6273 + j + 1))) =
      9445149730067829383064 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through51]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row52]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check53 :
    refinedCubicEnergyDiff 53 6913 128 (refinedSplineSample 7041) = 177437570881218244193 := by
  decide_cbv

private theorem row53 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (6913 + j) ^ 2 +
          refinedSplineSample (6913 + j) * refinedSplineSample (6913 + j + 1))) =
      177437570881218244193 :=
  ((refined_cubic_energy_diff_eq 53 6913 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check53

private theorem through53 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (6273 + j) ^ 2 +
          refinedSplineSample (6273 + j) * refinedSplineSample (6273 + j + 1))) =
      9622587300949047627257 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through52]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row53]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check54 :
    refinedCubicEnergyDiff 54 7041 128 (refinedSplineSample 7169) = 1567561980395630133369 := by
  decide_cbv

private theorem row54 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (7041 + j) ^ 2 +
          refinedSplineSample (7041 + j) * refinedSplineSample (7041 + j + 1))) =
      1567561980395630133369 :=
  ((refined_cubic_energy_diff_eq 54 7041 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check54

private theorem through54 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (6273 + j) ^ 2 +
          refinedSplineSample (6273 + j) * refinedSplineSample (6273 + j + 1))) =
      11190149281344677760626 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through53]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row54]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check55 :
    refinedCubicEnergyDiff 55 7169 128 (refinedSplineSample 7297) = 4943567742440090977368 := by
  decide_cbv

private theorem row55 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (7169 + j) ^ 2 +
          refinedSplineSample (7169 + j) * refinedSplineSample (7169 + j + 1))) =
      4943567742440090977368 :=
  ((refined_cubic_energy_diff_eq 55 7169 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check55

private theorem through55 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (6273 + j) ^ 2 +
          refinedSplineSample (6273 + j) * refinedSplineSample (6273 + j + 1))) =
      16133717023784768737994 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through54]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row55]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_48 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (6273 + j) ^ 2 +
          refinedSplineSample (6273 + j) * refinedSplineSample (6273 + j + 1))) =
      16133717023784768737994 :=
  through55

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
