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
private theorem check264 :
    refinedCubicEnergyDiff 264 33921 128 (refinedSplineSample 34049) =
      304595651776370507543305773194114 := by
  decide_cbv

private theorem row264 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (33921 + j) ^ 2 +
          refinedSplineSample (33921 + j) * refinedSplineSample (33921 + j + 1))) =
      304595651776370507543305773194114 :=
  ((refined_cubic_energy_diff_eq 264 33921 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check264

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check265 :
    refinedCubicEnergyDiff 265 34049 128 (refinedSplineSample 34177) =
      308105497857555643378020108842243 := by
  decide_cbv

private theorem row265 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (34049 + j) ^ 2 +
          refinedSplineSample (34049 + j) * refinedSplineSample (34049 + j + 1))) =
      308105497857555643378020108842243 :=
  ((refined_cubic_energy_diff_eq 265 34049 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check265

private theorem through265 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (33921 + j) ^ 2 +
          refinedSplineSample (33921 + j) * refinedSplineSample (33921 + j + 1))) =
      612701149633926150921325882036357 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row264]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row265]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check266 :
    refinedCubicEnergyDiff 266 34177 128 (refinedSplineSample 34305) =
      311554945334110343771554437287397 := by
  decide_cbv

private theorem row266 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (34177 + j) ^ 2 +
          refinedSplineSample (34177 + j) * refinedSplineSample (34177 + j + 1))) =
      311554945334110343771554437287397 :=
  ((refined_cubic_energy_diff_eq 266 34177 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check266

private theorem through266 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (33921 + j) ^ 2 +
          refinedSplineSample (33921 + j) * refinedSplineSample (33921 + j + 1))) =
      924256094968036494692880319323754 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through265]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row266]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check267 :
    refinedCubicEnergyDiff 267 34305 128 (refinedSplineSample 34433) =
      314942273244841721588767914967263 := by
  decide_cbv

private theorem row267 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (34305 + j) ^ 2 +
          refinedSplineSample (34305 + j) * refinedSplineSample (34305 + j + 1))) =
      314942273244841721588767914967263 :=
  ((refined_cubic_energy_diff_eq 267 34305 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check267

private theorem through267 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (33921 + j) ^ 2 +
          refinedSplineSample (33921 + j) * refinedSplineSample (33921 + j + 1))) =
      1239198368212878216281648234291017 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through266]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row267]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check268 :
    refinedCubicEnergyDiff 268 34433 128 (refinedSplineSample 34561) =
      318265761128655558153481519971060 := by
  decide_cbv

private theorem row268 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (34433 + j) ^ 2 +
          refinedSplineSample (34433 + j) * refinedSplineSample (34433 + j + 1))) =
      318265761128655558153481519971060 :=
  ((refined_cubic_energy_diff_eq 268 34433 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check268

private theorem through268 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (33921 + j) ^ 2 +
          refinedSplineSample (33921 + j) * refinedSplineSample (33921 + j + 1))) =
      1557464129341533774435129754262077 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through267]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row268]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check269 :
    refinedCubicEnergyDiff 269 34561 128 (refinedSplineSample 34689) =
      321523675925637019009366015502075 := by
  decide_cbv

private theorem row269 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (34561 + j) ^ 2 +
          refinedSplineSample (34561 + j) * refinedSplineSample (34561 + j + 1))) =
      321523675925637019009366015502075 :=
  ((refined_cubic_energy_diff_eq 269 34561 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check269

private theorem through269 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (33921 + j) ^ 2 +
          refinedSplineSample (33921 + j) * refinedSplineSample (33921 + j + 1))) =
      1878987805267170793444495769764152 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through268]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row269]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check270 :
    refinedCubicEnergyDiff 270 34689 128 (refinedSplineSample 34817) =
      324714423320698642881627440823980 := by
  decide_cbv

private theorem row270 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (34689 + j) ^ 2 +
          refinedSplineSample (34689 + j) * refinedSplineSample (34689 + j + 1))) =
      324714423320698642881627440823980 :=
  ((refined_cubic_energy_diff_eq 270 34689 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check270

private theorem through270 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (33921 + j) ^ 2 +
          refinedSplineSample (33921 + j) * refinedSplineSample (33921 + j + 1))) =
      2203702228587869436326123210588132 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through269]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row270]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check271 :
    refinedCubicEnergyDiff 271 34817 128 (refinedSplineSample 34945) =
      327836442010167469158597534813767 := by
  decide_cbv

private theorem row271 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (34817 + j) ^ 2 +
          refinedSplineSample (34817 + j) * refinedSplineSample (34817 + j + 1))) =
      327836442010167469158597534813767 :=
  ((refined_cubic_energy_diff_eq 271 34817 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check271

private theorem through271 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (33921 + j) ^ 2 +
          refinedSplineSample (33921 + j) * refinedSplineSample (33921 + j + 1))) =
      2531538670598036905484720745401899 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through270]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row271]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_264 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (33921 + j) ^ 2 +
          refinedSplineSample (33921 + j) * refinedSplineSample (33921 + j + 1))) =
      2531538670598036905484720745401899 :=
  through271

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
