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
private theorem check408 :
    refinedCubicEnergyDiff 408 52353 128 (refinedSplineSample 52481) =
      141877344852596217753675809546225 := by
  decide_cbv

private theorem row408 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (52353 + j) ^ 2 +
          refinedSplineSample (52353 + j) * refinedSplineSample (52353 + j + 1))) =
      141877344852596217753675809546225 :=
  ((refined_cubic_energy_diff_eq 408 52353 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check408

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check409 :
    refinedCubicEnergyDiff 409 52481 128 (refinedSplineSample 52609) =
      140114047105432553824309766798699 := by
  decide_cbv

private theorem row409 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (52481 + j) ^ 2 +
          refinedSplineSample (52481 + j) * refinedSplineSample (52481 + j + 1))) =
      140114047105432553824309766798699 :=
  ((refined_cubic_energy_diff_eq 409 52481 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check409

private theorem through409 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (52353 + j) ^ 2 +
          refinedSplineSample (52353 + j) * refinedSplineSample (52353 + j + 1))) =
      281991391958028771577985576344924 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row408]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row409]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check410 :
    refinedCubicEnergyDiff 410 52609 128 (refinedSplineSample 52737) =
      138372765782722150787190885601326 := by
  decide_cbv

private theorem row410 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (52609 + j) ^ 2 +
          refinedSplineSample (52609 + j) * refinedSplineSample (52609 + j + 1))) =
      138372765782722150787190885601326 :=
  ((refined_cubic_energy_diff_eq 410 52609 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check410

private theorem through410 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (52353 + j) ^ 2 +
          refinedSplineSample (52353 + j) * refinedSplineSample (52353 + j + 1))) =
      420364157740750922365176461946250 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through409]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row410]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check411 :
    refinedCubicEnergyDiff 411 52737 128 (refinedSplineSample 52865) =
      136653313458263881460098562049602 := by
  decide_cbv

private theorem row411 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (52737 + j) ^ 2 +
          refinedSplineSample (52737 + j) * refinedSplineSample (52737 + j + 1))) =
      136653313458263881460098562049602 :=
  ((refined_cubic_energy_diff_eq 411 52737 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check411

private theorem through411 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (52353 + j) ^ 2 +
          refinedSplineSample (52353 + j) * refinedSplineSample (52353 + j + 1))) =
      557017471199014803825275023995852 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through410]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row411]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check412 :
    refinedCubicEnergyDiff 412 52865 128 (refinedSplineSample 52993) =
      134955469720171260755225054851662 := by
  decide_cbv

private theorem row412 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (52865 + j) ^ 2 +
          refinedSplineSample (52865 + j) * refinedSplineSample (52865 + j + 1))) =
      134955469720171260755225054851662 :=
  ((refined_cubic_energy_diff_eq 412 52865 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check412

private theorem through412 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (52353 + j) ^ 2 +
          refinedSplineSample (52353 + j) * refinedSplineSample (52353 + j + 1))) =
      691972940919186064580500078847514 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through411]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row412]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check413 :
    refinedCubicEnergyDiff 413 52993 128 (refinedSplineSample 53121) =
      133278987731133619445120961977019 := by
  decide_cbv

private theorem row413 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (52993 + j) ^ 2 +
          refinedSplineSample (52993 + j) * refinedSplineSample (52993 + j + 1))) =
      133278987731133619445120961977019 :=
  ((refined_cubic_energy_diff_eq 413 52993 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check413

private theorem through413 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (52353 + j) ^ 2 +
          refinedSplineSample (52353 + j) * refinedSplineSample (52353 + j + 1))) =
      825251928650319684025621040824533 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through412]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row413]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check414 :
    refinedCubicEnergyDiff 414 53121 128 (refinedSplineSample 53249) =
      131623600396855825085138095178173 := by
  decide_cbv

private theorem row414 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (53121 + j) ^ 2 +
          refinedSplineSample (53121 + j) * refinedSplineSample (53121 + j + 1))) =
      131623600396855825085138095178173 :=
  ((refined_cubic_energy_diff_eq 414 53121 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check414

private theorem through414 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (52353 + j) ^ 2 +
          refinedSplineSample (52353 + j) * refinedSplineSample (52353 + j + 1))) =
      956875529047175509110759136002706 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through413]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row414]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check415 :
    refinedCubicEnergyDiff 415 53249 128 (refinedSplineSample 53377) =
      129989024388201176587108370311954 := by
  decide_cbv

private theorem row415 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (53249 + j) ^ 2 +
          refinedSplineSample (53249 + j) * refinedSplineSample (53249 + j + 1))) =
      129989024388201176587108370311954 :=
  ((refined_cubic_energy_diff_eq 415 53249 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check415

private theorem through415 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (52353 + j) ^ 2 +
          refinedSplineSample (52353 + j) * refinedSplineSample (52353 + j + 1))) =
      1086864553435376685697867506314660 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through414]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row415]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_408 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (52353 + j) ^ 2 +
          refinedSplineSample (52353 + j) * refinedSplineSample (52353 + j + 1))) =
      1086864553435376685697867506314660 :=
  through415

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
