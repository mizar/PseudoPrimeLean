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
private theorem check88 :
    refinedCubicEnergyDiff 88 11393 128 (refinedSplineSample 11521) = 307455321135924394889766 := by
  decide_cbv

private theorem row88 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (11393 + j) ^ 2 +
          refinedSplineSample (11393 + j) * refinedSplineSample (11393 + j + 1))) =
      307455321135924394889766 :=
  ((refined_cubic_energy_diff_eq 88 11393 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check88

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check89 :
    refinedCubicEnergyDiff 89 11521 128 (refinedSplineSample 11649) = 700421480680869255042285 := by
  decide_cbv

private theorem row89 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (11521 + j) ^ 2 +
          refinedSplineSample (11521 + j) * refinedSplineSample (11521 + j + 1))) =
      700421480680869255042285 :=
  ((refined_cubic_energy_diff_eq 89 11521 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check89

private theorem through89 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (11393 + j) ^ 2 +
          refinedSplineSample (11393 + j) * refinedSplineSample (11393 + j + 1))) =
      1007876801816793649932051 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row88]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row89]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check90 :
    refinedCubicEnergyDiff 90 11649 128 (refinedSplineSample 11777) =
      1426296365783055024751241 := by
  decide_cbv

private theorem row90 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (11649 + j) ^ 2 +
          refinedSplineSample (11649 + j) * refinedSplineSample (11649 + j + 1))) =
      1426296365783055024751241 :=
  ((refined_cubic_energy_diff_eq 90 11649 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check90

private theorem through90 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (11393 + j) ^ 2 +
          refinedSplineSample (11393 + j) * refinedSplineSample (11393 + j + 1))) =
      2434173167599848674683292 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through89]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row90]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check91 :
    refinedCubicEnergyDiff 91 11777 128 (refinedSplineSample 11905) =
      2586816030930018213656037 := by
  decide_cbv

private theorem row91 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (11777 + j) ^ 2 +
          refinedSplineSample (11777 + j) * refinedSplineSample (11777 + j + 1))) =
      2586816030930018213656037 :=
  ((refined_cubic_energy_diff_eq 91 11777 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check91

private theorem through91 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (11393 + j) ^ 2 +
          refinedSplineSample (11393 + j) * refinedSplineSample (11393 + j + 1))) =
      5020989198529866888339329 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through90]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row91]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check92 :
    refinedCubicEnergyDiff 92 11905 128 (refinedSplineSample 12033) =
      4228612748313382427627609 := by
  decide_cbv

private theorem row92 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (11905 + j) ^ 2 +
          refinedSplineSample (11905 + j) * refinedSplineSample (11905 + j + 1))) =
      4228612748313382427627609 :=
  ((refined_cubic_energy_diff_eq 92 11905 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check92

private theorem through92 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (11393 + j) ^ 2 +
          refinedSplineSample (11393 + j) * refinedSplineSample (11393 + j + 1))) =
      9249601946843249315966938 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through91]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row92]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check93 :
    refinedCubicEnergyDiff 93 12033 128 (refinedSplineSample 12161) =
      6297940697774646910038297 := by
  decide_cbv

private theorem row93 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (12033 + j) ^ 2 +
          refinedSplineSample (12033 + j) * refinedSplineSample (12033 + j + 1))) =
      6297940697774646910038297 :=
  ((refined_cubic_energy_diff_eq 93 12033 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check93

private theorem through93 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (11393 + j) ^ 2 +
          refinedSplineSample (11393 + j) * refinedSplineSample (11393 + j + 1))) =
      15547542644617896226005235 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through92]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row93]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check94 :
    refinedCubicEnergyDiff 94 12161 128 (refinedSplineSample 12289) =
      8621180198564086206359662 := by
  decide_cbv

private theorem row94 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (12161 + j) ^ 2 +
          refinedSplineSample (12161 + j) * refinedSplineSample (12161 + j + 1))) =
      8621180198564086206359662 :=
  ((refined_cubic_energy_diff_eq 94 12161 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check94

private theorem through94 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (11393 + j) ^ 2 +
          refinedSplineSample (11393 + j) * refinedSplineSample (11393 + j + 1))) =
      24168722843181982432364897 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through93]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row94]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check95 :
    refinedCubicEnergyDiff 95 12289 128 (refinedSplineSample 12417) =
      10907325499217530780791310 := by
  decide_cbv

private theorem row95 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (12289 + j) ^ 2 +
          refinedSplineSample (12289 + j) * refinedSplineSample (12289 + j + 1))) =
      10907325499217530780791310 :=
  ((refined_cubic_energy_diff_eq 95 12289 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check95

private theorem through95 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (11393 + j) ^ 2 +
          refinedSplineSample (11393 + j) * refinedSplineSample (11393 + j + 1))) =
      35076048342399513213156207 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through94]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row95]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_88 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (11393 + j) ^ 2 +
          refinedSplineSample (11393 + j) * refinedSplineSample (11393 + j + 1))) =
      35076048342399513213156207 :=
  through95

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
