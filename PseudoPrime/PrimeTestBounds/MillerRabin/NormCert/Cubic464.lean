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
private theorem check464 :
    refinedCubicEnergyDiff 464 59521 128 (refinedSplineSample 59649) =
      70460873238980399541020148653995 := by
  decide_cbv

private theorem row464 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (59521 + j) ^ 2 +
          refinedSplineSample (59521 + j) * refinedSplineSample (59521 + j + 1))) =
      70460873238980399541020148653995 :=
  ((refined_cubic_energy_diff_eq 464 59521 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check464

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check465 :
    refinedCubicEnergyDiff 465 59649 128 (refinedSplineSample 59777) =
      69585593182250107228706136742568 := by
  decide_cbv

private theorem row465 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (59649 + j) ^ 2 +
          refinedSplineSample (59649 + j) * refinedSplineSample (59649 + j + 1))) =
      69585593182250107228706136742568 :=
  ((refined_cubic_energy_diff_eq 465 59649 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check465

private theorem through465 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (59521 + j) ^ 2 +
          refinedSplineSample (59521 + j) * refinedSplineSample (59521 + j + 1))) =
      140046466421230506769726285396563 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row464]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row465]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check466 :
    refinedCubicEnergyDiff 466 59777 128 (refinedSplineSample 59905) =
      68721185378906164441075373098310 := by
  decide_cbv

private theorem row466 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (59777 + j) ^ 2 +
          refinedSplineSample (59777 + j) * refinedSplineSample (59777 + j + 1))) =
      68721185378906164441075373098310 :=
  ((refined_cubic_energy_diff_eq 466 59777 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check466

private theorem through466 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (59521 + j) ^ 2 +
          refinedSplineSample (59521 + j) * refinedSplineSample (59521 + j + 1))) =
      208767651800136671210801658494873 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through465]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row466]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check467 :
    refinedCubicEnergyDiff 467 59905 128 (refinedSplineSample 60033) =
      67867514888701988143660282566259 := by
  decide_cbv

private theorem row467 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (59905 + j) ^ 2 +
          refinedSplineSample (59905 + j) * refinedSplineSample (59905 + j + 1))) =
      67867514888701988143660282566259 :=
  ((refined_cubic_energy_diff_eq 467 59905 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check467

private theorem through467 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (59521 + j) ^ 2 +
          refinedSplineSample (59521 + j) * refinedSplineSample (59521 + j + 1))) =
      276635166688838659354461941061132 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through466]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row467]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check468 :
    refinedCubicEnergyDiff 468 60033 128 (refinedSplineSample 60161) =
      67024448790301905427918294465117 := by
  decide_cbv

private theorem row468 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (60033 + j) ^ 2 +
          refinedSplineSample (60033 + j) * refinedSplineSample (60033 + j + 1))) =
      67024448790301905427918294465117 :=
  ((refined_cubic_energy_diff_eq 468 60033 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check468

private theorem through468 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (59521 + j) ^ 2 +
          refinedSplineSample (59521 + j) * refinedSplineSample (59521 + j + 1))) =
      343659615479140564782380235526249 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through467]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row468]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check469 :
    refinedCubicEnergyDiff 469 60161 128 (refinedSplineSample 60289) =
      66191855841976198491344918448109 := by
  decide_cbv

private theorem row469 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (60161 + j) ^ 2 +
          refinedSplineSample (60161 + j) * refinedSplineSample (60161 + j + 1))) =
      66191855841976198491344918448109 :=
  ((refined_cubic_energy_diff_eq 469 60161 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check469

private theorem through469 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (59521 + j) ^ 2 +
          refinedSplineSample (59521 + j) * refinedSplineSample (59521 + j + 1))) =
      409851471321116763273725153974358 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through468]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row469]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check470 :
    refinedCubicEnergyDiff 470 60289 128 (refinedSplineSample 60417) =
      65369606281398017278844001158554 := by
  decide_cbv

private theorem row470 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (60289 + j) ^ 2 +
          refinedSplineSample (60289 + j) * refinedSplineSample (60289 + j + 1))) =
      65369606281398017278844001158554 :=
  ((refined_cubic_energy_diff_eq 470 60289 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check470

private theorem through470 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (59521 + j) ^ 2 +
          refinedSplineSample (59521 + j) * refinedSplineSample (59521 + j + 1))) =
      475221077602514780552569155132912 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through469]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row470]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check471 :
    refinedCubicEnergyDiff 471 60417 128 (refinedSplineSample 60545) =
      64557572178523116020601225566235 := by
  decide_cbv

private theorem row471 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (60417 + j) ^ 2 +
          refinedSplineSample (60417 + j) * refinedSplineSample (60417 + j + 1))) =
      64557572178523116020601225566235 :=
  ((refined_cubic_energy_diff_eq 471 60417 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check471

private theorem through471 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (59521 + j) ^ 2 +
          refinedSplineSample (59521 + j) * refinedSplineSample (59521 + j + 1))) =
      539778649781037896573170380699147 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through470]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row471]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_464 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (59521 + j) ^ 2 +
          refinedSplineSample (59521 + j) * refinedSplineSample (59521 + j + 1))) =
      539778649781037896573170380699147 :=
  through471

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
