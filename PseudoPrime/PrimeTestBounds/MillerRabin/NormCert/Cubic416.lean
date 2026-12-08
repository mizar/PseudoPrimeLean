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
private theorem check416 :
    refinedCubicEnergyDiff 416 53377 128 (refinedSplineSample 53505) =
      128374965223860655467176446092014 := by
  decide_cbv

private theorem row416 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (53377 + j) ^ 2 +
          refinedSplineSample (53377 + j) * refinedSplineSample (53377 + j + 1))) =
      128374965223860655467176446092014 :=
  ((refined_cubic_energy_diff_eq 416 53377 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check416

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check417 :
    refinedCubicEnergyDiff 417 53505 128 (refinedSplineSample 53633) =
      126781120810396999139803452805610 := by
  decide_cbv

private theorem row417 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (53505 + j) ^ 2 +
          refinedSplineSample (53505 + j) * refinedSplineSample (53505 + j + 1))) =
      126781120810396999139803452805610 :=
  ((refined_cubic_energy_diff_eq 417 53505 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check417

private theorem through417 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (53377 + j) ^ 2 +
          refinedSplineSample (53377 + j) * refinedSplineSample (53377 + j + 1))) =
      255156086034257654606979898897624 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row416]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row417]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check418 :
    refinedCubicEnergyDiff 418 53633 128 (refinedSplineSample 53761) =
      125207187536001019772633866450694 := by
  decide_cbv

private theorem row418 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (53633 + j) ^ 2 +
          refinedSplineSample (53633 + j) * refinedSplineSample (53633 + j + 1))) =
      125207187536001019772633866450694 :=
  ((refined_cubic_energy_diff_eq 418 53633 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check418

private theorem through418 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (53377 + j) ^ 2 +
          refinedSplineSample (53377 + j) * refinedSplineSample (53377 + j + 1))) =
      380363273570258674379613765348318 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through417]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row418]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check419 :
    refinedCubicEnergyDiff 419 53761 128 (refinedSplineSample 53889) =
      123652869040319921803977211253793 := by
  decide_cbv

private theorem row419 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (53761 + j) ^ 2 +
          refinedSplineSample (53761 + j) * refinedSplineSample (53761 + j + 1))) =
      123652869040319921803977211253793 :=
  ((refined_cubic_energy_diff_eq 419 53761 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check419

private theorem through419 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (53377 + j) ^ 2 +
          refinedSplineSample (53377 + j) * refinedSplineSample (53377 + j + 1))) =
      504016142610578596183590976602111 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through418]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row419]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check420 :
    refinedCubicEnergyDiff 420 53889 128 (refinedSplineSample 54017) =
      122117877328625474595787389445665 := by
  decide_cbv

private theorem row420 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (53889 + j) ^ 2 +
          refinedSplineSample (53889 + j) * refinedSplineSample (53889 + j + 1))) =
      122117877328625474595787389445665 :=
  ((refined_cubic_energy_diff_eq 420 53889 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check420

private theorem through420 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (53377 + j) ^ 2 +
          refinedSplineSample (53377 + j) * refinedSplineSample (53377 + j + 1))) =
      626134019939204070779378366047776 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through419]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row420]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check421 :
    refinedCubicEnergyDiff 421 54017 128 (refinedSplineSample 54145) =
      120601930134697829839849867252808 := by
  decide_cbv

private theorem row421 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (54017 + j) ^ 2 +
          refinedSplineSample (54017 + j) * refinedSplineSample (54017 + j + 1))) =
      120601930134697829839849867252808 :=
  ((refined_cubic_energy_diff_eq 421 54017 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check421

private theorem through421 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (53377 + j) ^ 2 +
          refinedSplineSample (53377 + j) * refinedSplineSample (53377 + j + 1))) =
      746735950073901900619228233300584 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through420]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row421]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check422 :
    refinedCubicEnergyDiff 422 54145 128 (refinedSplineSample 54273) =
      119104752786082506456806317283717 := by
  decide_cbv

private theorem row422 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (54145 + j) ^ 2 +
          refinedSplineSample (54145 + j) * refinedSplineSample (54145 + j + 1))) =
      119104752786082506456806317283717 :=
  ((refined_cubic_energy_diff_eq 422 54145 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check422

private theorem through422 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (53377 + j) ^ 2 +
          refinedSplineSample (53377 + j) * refinedSplineSample (53377 + j + 1))) =
      865840702859984407076034550584301 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through421]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row422]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check423 :
    refinedCubicEnergyDiff 423 54273 128 (refinedSplineSample 54401) =
      117626081471610871061479340932779 := by
  decide_cbv

private theorem row423 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (54273 + j) ^ 2 +
          refinedSplineSample (54273 + j) * refinedSplineSample (54273 + j + 1))) =
      117626081471610871061479340932779 :=
  ((refined_cubic_energy_diff_eq 423 54273 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check423

private theorem through423 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (53377 + j) ^ 2 +
          refinedSplineSample (53377 + j) * refinedSplineSample (53377 + j + 1))) =
      983466784331595278137513891517080 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through422]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row423]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_416 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (53377 + j) ^ 2 +
          refinedSplineSample (53377 + j) * refinedSplineSample (53377 + j + 1))) =
      983466784331595278137513891517080 :=
  through423

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
