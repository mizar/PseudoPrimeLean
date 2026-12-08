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
private theorem check392 :
    refinedCubicEnergyDiff 392 50305 128 (refinedSplineSample 50433) =
      173181107906566781578043664031113 := by
  decide_cbv

private theorem row392 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (50305 + j) ^ 2 +
          refinedSplineSample (50305 + j) * refinedSplineSample (50305 + j + 1))) =
      173181107906566781578043664031113 :=
  ((refined_cubic_energy_diff_eq 392 50305 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check392

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check393 :
    refinedCubicEnergyDiff 393 50433 128 (refinedSplineSample 50561) =
      171046700946034446942004768331453 := by
  decide_cbv

private theorem row393 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (50433 + j) ^ 2 +
          refinedSplineSample (50433 + j) * refinedSplineSample (50433 + j + 1))) =
      171046700946034446942004768331453 :=
  ((refined_cubic_energy_diff_eq 393 50433 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check393

private theorem through393 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (50305 + j) ^ 2 +
          refinedSplineSample (50305 + j) * refinedSplineSample (50305 + j + 1))) =
      344227808852601228520048432362566 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row392]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row393]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check394 :
    refinedCubicEnergyDiff 394 50561 128 (refinedSplineSample 50689) =
      168937705806385506617094712389456 := by
  decide_cbv

private theorem row394 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (50561 + j) ^ 2 +
          refinedSplineSample (50561 + j) * refinedSplineSample (50561 + j + 1))) =
      168937705806385506617094712389456 :=
  ((refined_cubic_energy_diff_eq 394 50561 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check394

private theorem through394 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (50305 + j) ^ 2 +
          refinedSplineSample (50305 + j) * refinedSplineSample (50305 + j + 1))) =
      513165514658986735137143144752022 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through393]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row394]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check395 :
    refinedCubicEnergyDiff 395 50689 128 (refinedSplineSample 50817) =
      166853526237683154679528853645727 := by
  decide_cbv

private theorem row395 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (50689 + j) ^ 2 +
          refinedSplineSample (50689 + j) * refinedSplineSample (50689 + j + 1))) =
      166853526237683154679528853645727 :=
  ((refined_cubic_energy_diff_eq 395 50689 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check395

private theorem through395 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (50305 + j) ^ 2 +
          refinedSplineSample (50305 + j) * refinedSplineSample (50305 + j + 1))) =
      680019040896669889816671998397749 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through394]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row395]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check396 :
    refinedCubicEnergyDiff 396 50817 128 (refinedSplineSample 50945) =
      164793653692641928667310355997939 := by
  decide_cbv

private theorem row396 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (50817 + j) ^ 2 +
          refinedSplineSample (50817 + j) * refinedSplineSample (50817 + j + 1))) =
      164793653692641928667310355997939 :=
  ((refined_cubic_energy_diff_eq 396 50817 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check396

private theorem through396 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (50305 + j) ^ 2 +
          refinedSplineSample (50305 + j) * refinedSplineSample (50305 + j + 1))) =
      844812694589311818483982354395688 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through395]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row396]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check397 :
    refinedCubicEnergyDiff 397 50945 128 (refinedSplineSample 51073) =
      162757664923255241407775313439166 := by
  decide_cbv

private theorem row397 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (50945 + j) ^ 2 +
          refinedSplineSample (50945 + j) * refinedSplineSample (50945 + j + 1))) =
      162757664923255241407775313439166 :=
  ((refined_cubic_energy_diff_eq 397 50945 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check397

private theorem through397 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (50305 + j) ^ 2 +
          refinedSplineSample (50305 + j) * refinedSplineSample (50305 + j + 1))) =
      1007570359512567059891757667834854 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through396]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row397]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check398 :
    refinedCubicEnergyDiff 398 51073 128 (refinedSplineSample 51201) =
      160745216549315717784252619327005 := by
  decide_cbv

private theorem row398 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (51073 + j) ^ 2 +
          refinedSplineSample (51073 + j) * refinedSplineSample (51073 + j + 1))) =
      160745216549315717784252619327005 :=
  ((refined_cubic_energy_diff_eq 398 51073 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check398

private theorem through398 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (50305 + j) ^ 2 +
          refinedSplineSample (50305 + j) * refinedSplineSample (50305 + j + 1))) =
      1168315576061882777676010287161859 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through397]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row398]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check399 :
    refinedCubicEnergyDiff 399 51201 128 (refinedSplineSample 51329) =
      158756036750910284561589881677075 := by
  decide_cbv

private theorem row399 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (51201 + j) ^ 2 +
          refinedSplineSample (51201 + j) * refinedSplineSample (51201 + j + 1))) =
      158756036750910284561589881677075 :=
  ((refined_cubic_energy_diff_eq 399 51201 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check399

private theorem through399 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (50305 + j) ^ 2 +
          refinedSplineSample (50305 + j) * refinedSplineSample (50305 + j + 1))) =
      1327071612812793062237600168838934 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through398]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row399]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_392 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (50305 + j) ^ 2 +
          refinedSplineSample (50305 + j) * refinedSplineSample (50305 + j + 1))) =
      1327071612812793062237600168838934 :=
  through399

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
