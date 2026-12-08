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
private theorem check368 :
    refinedCubicEnergyDiff 368 47233 128 (refinedSplineSample 47361) =
      234423374576458744977058840573156 := by
  decide_cbv

private theorem row368 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (47233 + j) ^ 2 +
          refinedSplineSample (47233 + j) * refinedSplineSample (47233 + j + 1))) =
      234423374576458744977058840573156 :=
  ((refined_cubic_energy_diff_eq 368 47233 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check368

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check369 :
    refinedCubicEnergyDiff 369 47361 128 (refinedSplineSample 47489) =
      231415572254528115559664896606657 := by
  decide_cbv

private theorem row369 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (47361 + j) ^ 2 +
          refinedSplineSample (47361 + j) * refinedSplineSample (47361 + j + 1))) =
      231415572254528115559664896606657 :=
  ((refined_cubic_energy_diff_eq 369 47361 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check369

private theorem through369 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (47233 + j) ^ 2 +
          refinedSplineSample (47233 + j) * refinedSplineSample (47233 + j + 1))) =
      465838946830986860536723737179813 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row368]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row369]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check370 :
    refinedCubicEnergyDiff 370 47489 128 (refinedSplineSample 47617) =
      228449093983743380070318689759087 := by
  decide_cbv

private theorem row370 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (47489 + j) ^ 2 +
          refinedSplineSample (47489 + j) * refinedSplineSample (47489 + j + 1))) =
      228449093983743380070318689759087 :=
  ((refined_cubic_energy_diff_eq 370 47489 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check370

private theorem through370 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (47233 + j) ^ 2 +
          refinedSplineSample (47233 + j) * refinedSplineSample (47233 + j + 1))) =
      694288040814730240607042426938900 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through369]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row370]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check371 :
    refinedCubicEnergyDiff 371 47617 128 (refinedSplineSample 47745) =
      225524569692674802221333750675415 := by
  decide_cbv

private theorem row371 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (47617 + j) ^ 2 +
          refinedSplineSample (47617 + j) * refinedSplineSample (47617 + j + 1))) =
      225524569692674802221333750675415 :=
  ((refined_cubic_energy_diff_eq 371 47617 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check371

private theorem through371 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (47233 + j) ^ 2 +
          refinedSplineSample (47233 + j) * refinedSplineSample (47233 + j + 1))) =
      919812610507405042828376177614315 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through370]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row371]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check372 :
    refinedCubicEnergyDiff 372 47745 128 (refinedSplineSample 47873) =
      222642417033131282590693140910324 := by
  decide_cbv

private theorem row372 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (47745 + j) ^ 2 +
          refinedSplineSample (47745 + j) * refinedSplineSample (47745 + j + 1))) =
      222642417033131282590693140910324 :=
  ((refined_cubic_energy_diff_eq 372 47745 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check372

private theorem through372 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (47233 + j) ^ 2 +
          refinedSplineSample (47233 + j) * refinedSplineSample (47233 + j + 1))) =
      1142455027540536325419069318524639 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through371]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row372]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check373 :
    refinedCubicEnergyDiff 373 47873 128 (refinedSplineSample 48001) =
      219802847442419565428494345415005 := by
  decide_cbv

private theorem row373 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (47873 + j) ^ 2 +
          refinedSplineSample (47873 + j) * refinedSplineSample (47873 + j + 1))) =
      219802847442419565428494345415005 :=
  ((refined_cubic_energy_diff_eq 373 47873 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check373

private theorem through373 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (47233 + j) ^ 2 +
          refinedSplineSample (47233 + j) * refinedSplineSample (47233 + j + 1))) =
      1362257874982955890847563663939644 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through372]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row373]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check374 :
    refinedCubicEnergyDiff 374 48001 128 (refinedSplineSample 48129) =
      217005874931655045786311218013160 := by
  decide_cbv

private theorem row374 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (48001 + j) ^ 2 +
          refinedSplineSample (48001 + j) * refinedSplineSample (48001 + j + 1))) =
      217005874931655045786311218013160 :=
  ((refined_cubic_energy_diff_eq 374 48001 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check374

private theorem through374 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (47233 + j) ^ 2 +
          refinedSplineSample (47233 + j) * refinedSplineSample (47233 + j + 1))) =
      1579263749914610936633874881952804 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through373]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row374]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check375 :
    refinedCubicEnergyDiff 375 48129 128 (refinedSplineSample 48257) =
      214251331931101838106860159102005 := by
  decide_cbv

private theorem row375 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (48129 + j) ^ 2 +
          refinedSplineSample (48129 + j) * refinedSplineSample (48129 + j + 1))) =
      214251331931101838106860159102005 :=
  ((refined_cubic_energy_diff_eq 375 48129 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check375

private theorem through375 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (47233 + j) ^ 2 +
          refinedSplineSample (47233 + j) * refinedSplineSample (47233 + j + 1))) =
      1793515081845712774740735041054809 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through374]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row375]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_368 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (47233 + j) ^ 2 +
          refinedSplineSample (47233 + j) * refinedSplineSample (47233 + j + 1))) =
      1793515081845712774740735041054809 :=
  through375

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
