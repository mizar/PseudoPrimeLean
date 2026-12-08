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
private theorem check344 :
    refinedCubicEnergyDiff 344 44161 128 (refinedSplineSample 44289) =
      313673724259693562428893534454604 := by
  decide_cbv

private theorem row344 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (44161 + j) ^ 2 +
          refinedSplineSample (44161 + j) * refinedSplineSample (44161 + j + 1))) =
      313673724259693562428893534454604 :=
  ((refined_cubic_energy_diff_eq 344 44161 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check344

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check345 :
    refinedCubicEnergyDiff 345 44289 128 (refinedSplineSample 44417) =
      310392626735669179061345944100362 := by
  decide_cbv

private theorem row345 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (44289 + j) ^ 2 +
          refinedSplineSample (44289 + j) * refinedSplineSample (44289 + j + 1))) =
      310392626735669179061345944100362 :=
  ((refined_cubic_energy_diff_eq 345 44289 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check345

private theorem through345 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (44161 + j) ^ 2 +
          refinedSplineSample (44161 + j) * refinedSplineSample (44161 + j + 1))) =
      624066350995362741490239478554966 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row344]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row345]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check346 :
    refinedCubicEnergyDiff 346 44417 128 (refinedSplineSample 44545) =
      307081017698803950795486450731178 := by
  decide_cbv

private theorem row346 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (44417 + j) ^ 2 +
          refinedSplineSample (44417 + j) * refinedSplineSample (44417 + j + 1))) =
      307081017698803950795486450731178 :=
  ((refined_cubic_energy_diff_eq 346 44417 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check346

private theorem through346 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (44161 + j) ^ 2 +
          refinedSplineSample (44161 + j) * refinedSplineSample (44161 + j + 1))) =
      931147368694166692285725929286144 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through345]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row346]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check347 :
    refinedCubicEnergyDiff 347 44545 128 (refinedSplineSample 44673) =
      303743160005196224891073740574315 := by
  decide_cbv

private theorem row347 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (44545 + j) ^ 2 +
          refinedSplineSample (44545 + j) * refinedSplineSample (44545 + j + 1))) =
      303743160005196224891073740574315 :=
  ((refined_cubic_energy_diff_eq 347 44545 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check347

private theorem through347 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (44161 + j) ^ 2 +
          refinedSplineSample (44161 + j) * refinedSplineSample (44161 + j + 1))) =
      1234890528699362917176799669860459 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through346]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row347]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check348 :
    refinedCubicEnergyDiff 348 44673 128 (refinedSplineSample 44801) =
      300383321190208915287620546879301 := by
  decide_cbv

private theorem row348 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (44673 + j) ^ 2 +
          refinedSplineSample (44673 + j) * refinedSplineSample (44673 + j + 1))) =
      300383321190208915287620546879301 :=
  ((refined_cubic_energy_diff_eq 348 44673 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check348

private theorem through348 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (44161 + j) ^ 2 +
          refinedSplineSample (44161 + j) * refinedSplineSample (44161 + j + 1))) =
      1535273849889571832464420216739760 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through347]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row348]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check349 :
    refinedCubicEnergyDiff 349 44801 128 (refinedSplineSample 44929) =
      297005786380892128506631905903969 := by
  decide_cbv

private theorem row349 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (44801 + j) ^ 2 +
          refinedSplineSample (44801 + j) * refinedSplineSample (44801 + j + 1))) =
      297005786380892128506631905903969 :=
  ((refined_cubic_energy_diff_eq 349 44801 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check349

private theorem through349 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (44161 + j) ^ 2 +
          refinedSplineSample (44161 + j) * refinedSplineSample (44161 + j + 1))) =
      1832279636270463960971052122643729 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through348]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row349]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check350 :
    refinedCubicEnergyDiff 350 44929 128 (refinedSplineSample 45057) =
      293614754214558204717939981701942 := by
  decide_cbv

private theorem row350 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (44929 + j) ^ 2 +
          refinedSplineSample (44929 + j) * refinedSplineSample (44929 + j + 1))) =
      293614754214558204717939981701942 :=
  ((refined_cubic_energy_diff_eq 350 44929 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check350

private theorem through350 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (44161 + j) ^ 2 +
          refinedSplineSample (44161 + j) * refinedSplineSample (44161 + j + 1))) =
      2125894390485022165688992104345671 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through349]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row350]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check351 :
    refinedCubicEnergyDiff 351 45057 128 (refinedSplineSample 45185) =
      290214352052391859266381897142617 := by
  decide_cbv

private theorem row351 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (45057 + j) ^ 2 +
          refinedSplineSample (45057 + j) * refinedSplineSample (45057 + j + 1))) =
      290214352052391859266381897142617 :=
  ((refined_cubic_energy_diff_eq 351 45057 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check351

private theorem through351 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (44161 + j) ^ 2 +
          refinedSplineSample (44161 + j) * refinedSplineSample (44161 + j + 1))) =
      2416108742537414024955374001488288 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through350]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row351]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_344 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (44161 + j) ^ 2 +
          refinedSplineSample (44161 + j) * refinedSplineSample (44161 + j + 1))) =
      2416108742537414024955374001488288 :=
  through351

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
