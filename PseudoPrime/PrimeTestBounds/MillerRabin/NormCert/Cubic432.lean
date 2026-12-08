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
private theorem check432 :
    refinedCubicEnergyDiff 432 55425 128 (refinedSplineSample 55553) =
      105113118980541249588192663020272 := by
  decide_cbv

private theorem row432 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (55425 + j) ^ 2 +
          refinedSplineSample (55425 + j) * refinedSplineSample (55425 + j + 1))) =
      105113118980541249588192663020272 :=
  ((refined_cubic_energy_diff_eq 432 55425 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check432

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check433 :
    refinedCubicEnergyDiff 433 55553 128 (refinedSplineSample 55681) =
      103807438936081861392681786115499 := by
  decide_cbv

private theorem row433 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (55553 + j) ^ 2 +
          refinedSplineSample (55553 + j) * refinedSplineSample (55553 + j + 1))) =
      103807438936081861392681786115499 :=
  ((refined_cubic_energy_diff_eq 433 55553 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check433

private theorem through433 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (55425 + j) ^ 2 +
          refinedSplineSample (55425 + j) * refinedSplineSample (55425 + j + 1))) =
      208920557916623110980874449135771 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row432]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row433]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check434 :
    refinedCubicEnergyDiff 434 55681 128 (refinedSplineSample 55809) =
      102517988317442466707789794027271 := by
  decide_cbv

private theorem row434 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (55681 + j) ^ 2 +
          refinedSplineSample (55681 + j) * refinedSplineSample (55681 + j + 1))) =
      102517988317442466707789794027271 :=
  ((refined_cubic_energy_diff_eq 434 55681 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check434

private theorem through434 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (55425 + j) ^ 2 +
          refinedSplineSample (55425 + j) * refinedSplineSample (55425 + j + 1))) =
      311438546234065577688664243163042 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through433]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row434]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check435 :
    refinedCubicEnergyDiff 435 55809 128 (refinedSplineSample 55937) =
      101244573518077583703932274847512 := by
  decide_cbv

private theorem row435 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (55809 + j) ^ 2 +
          refinedSplineSample (55809 + j) * refinedSplineSample (55809 + j + 1))) =
      101244573518077583703932274847512 :=
  ((refined_cubic_energy_diff_eq 435 55809 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check435

private theorem through435 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (55425 + j) ^ 2 +
          refinedSplineSample (55425 + j) * refinedSplineSample (55425 + j + 1))) =
      412683119752143161392596518010554 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through434]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row435]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check436 :
    refinedCubicEnergyDiff 436 55937 128 (refinedSplineSample 56065) =
      99986998901777379464807338406552 := by
  decide_cbv

private theorem row436 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (55937 + j) ^ 2 +
          refinedSplineSample (55937 + j) * refinedSplineSample (55937 + j + 1))) =
      99986998901777379464807338406552 :=
  ((refined_cubic_energy_diff_eq 436 55937 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check436

private theorem through436 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (55425 + j) ^ 2 +
          refinedSplineSample (55425 + j) * refinedSplineSample (55425 + j + 1))) =
      512670118653920540857403856417106 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through435]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row436]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check437 :
    refinedCubicEnergyDiff 437 56065 128 (refinedSplineSample 56193) =
      98745068641093303983270093218853 := by
  decide_cbv

private theorem row437 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (56065 + j) ^ 2 +
          refinedSplineSample (56065 + j) * refinedSplineSample (56065 + j + 1))) =
      98745068641093303983270093218853 :=
  ((refined_cubic_energy_diff_eq 437 56065 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check437

private theorem through437 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (55425 + j) ^ 2 +
          refinedSplineSample (55425 + j) * refinedSplineSample (55425 + j + 1))) =
      611415187295013844840673949635959 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through436]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row437]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check438 :
    refinedCubicEnergyDiff 438 56193 128 (refinedSplineSample 56321) =
      97518588845864738067882778445723 := by
  decide_cbv

private theorem row438 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (56193 + j) ^ 2 +
          refinedSplineSample (56193 + j) * refinedSplineSample (56193 + j + 1))) =
      97518588845864738067882778445723 :=
  ((refined_cubic_energy_diff_eq 438 56193 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check438

private theorem through438 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (55425 + j) ^ 2 +
          refinedSplineSample (55425 + j) * refinedSplineSample (55425 + j + 1))) =
      708933776140878582908556728081682 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through437]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row438]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check439 :
    refinedCubicEnergyDiff 439 56321 128 (refinedSplineSample 56449) =
      96307365073672449622649228588613 := by
  decide_cbv

private theorem row439 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (56321 + j) ^ 2 +
          refinedSplineSample (56321 + j) * refinedSplineSample (56321 + j + 1))) =
      96307365073672449622649228588613 :=
  ((refined_cubic_energy_diff_eq 439 56321 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check439

private theorem through439 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (55425 + j) ^ 2 +
          refinedSplineSample (55425 + j) * refinedSplineSample (55425 + j + 1))) =
      805241141214551032531205956670295 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through438]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row439]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_432 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (55425 + j) ^ 2 +
          refinedSplineSample (55425 + j) * refinedSplineSample (55425 + j + 1))) =
      805241141214551032531205956670295 :=
  through439

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
