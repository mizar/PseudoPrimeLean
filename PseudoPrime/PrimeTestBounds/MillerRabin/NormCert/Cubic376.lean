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
private theorem check376 :
    refinedCubicEnergyDiff 376 48257 128 (refinedSplineSample 48385) =
      211538884214216942371467105135232 := by
  decide_cbv

private theorem row376 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (48257 + j) ^ 2 +
          refinedSplineSample (48257 + j) * refinedSplineSample (48257 + j + 1))) =
      211538884214216942371467105135232 :=
  ((refined_cubic_energy_diff_eq 376 48257 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check376

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check377 :
    refinedCubicEnergyDiff 377 48385 128 (refinedSplineSample 48513) =
      208868039606495909844920488606173 := by
  decide_cbv

private theorem row377 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (48385 + j) ^ 2 +
          refinedSplineSample (48385 + j) * refinedSplineSample (48385 + j + 1))) =
      208868039606495909844920488606173 :=
  ((refined_cubic_energy_diff_eq 377 48385 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check377

private theorem through377 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (48257 + j) ^ 2 +
          refinedSplineSample (48257 + j) * refinedSplineSample (48257 + j + 1))) =
      420406923820712852216387593741405 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row376]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row377]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check378 :
    refinedCubicEnergyDiff 378 48513 128 (refinedSplineSample 48641) =
      206238162946835416988155755222243 := by
  decide_cbv

private theorem row378 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (48513 + j) ^ 2 +
          refinedSplineSample (48513 + j) * refinedSplineSample (48513 + j + 1))) =
      206238162946835416988155755222243 :=
  ((refined_cubic_energy_diff_eq 378 48513 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check378

private theorem through378 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (48257 + j) ^ 2 +
          refinedSplineSample (48257 + j) * refinedSplineSample (48257 + j + 1))) =
      626645086767548269204543348963648 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through377]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row378]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check379 :
    refinedCubicEnergyDiff 379 48641 128 (refinedSplineSample 48769) =
      203648496424062656509536387069017 := by
  decide_cbv

private theorem row379 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (48641 + j) ^ 2 +
          refinedSplineSample (48641 + j) * refinedSplineSample (48641 + j + 1))) =
      203648496424062656509536387069017 :=
  ((refined_cubic_energy_diff_eq 379 48641 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check379

private theorem through379 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (48257 + j) ^ 2 +
          refinedSplineSample (48257 + j) * refinedSplineSample (48257 + j + 1))) =
      830293583191610925714079736032665 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through378]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row379]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check380 :
    refinedCubicEnergyDiff 380 48769 128 (refinedSplineSample 48897) =
      201098178081882751497720271740486 := by
  decide_cbv

private theorem row380 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (48769 + j) ^ 2 +
          refinedSplineSample (48769 + j) * refinedSplineSample (48769 + j + 1))) =
      201098178081882751497720271740486 :=
  ((refined_cubic_energy_diff_eq 380 48769 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check380

private theorem through380 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (48257 + j) ^ 2 +
          refinedSplineSample (48257 + j) * refinedSplineSample (48257 + j + 1))) =
      1031391761273493677211800007773151 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through379]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row380]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check381 :
    refinedCubicEnergyDiff 381 48897 128 (refinedSplineSample 49025) =
      198586259509173363714254432385792 := by
  decide_cbv

private theorem row381 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (48897 + j) ^ 2 +
          refinedSplineSample (48897 + j) * refinedSplineSample (48897 + j + 1))) =
      198586259509173363714254432385792 :=
  ((refined_cubic_energy_diff_eq 381 48897 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check381

private theorem through381 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (48257 + j) ^ 2 +
          refinedSplineSample (48257 + j) * refinedSplineSample (48257 + j + 1))) =
      1229978020782667040926054440158943 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through380]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row381]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check382 :
    refinedCubicEnergyDiff 382 49025 128 (refinedSplineSample 49153) =
      196111721450801613844917824258516 := by
  decide_cbv

private theorem row382 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (49025 + j) ^ 2 +
          refinedSplineSample (49025 + j) * refinedSplineSample (49025 + j + 1))) =
      196111721450801613844917824258516 :=
  ((refined_cubic_energy_diff_eq 382 49025 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check382

private theorem through382 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (48257 + j) ^ 2 +
          refinedSplineSample (48257 + j) * refinedSplineSample (48257 + j + 1))) =
      1426089742233468654770972264417459 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through381]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row382]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check383 :
    refinedCubicEnergyDiff 383 49153 128 (refinedSplineSample 49281) =
      193673491848243132159054551452134 := by
  decide_cbv

private theorem row383 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (49153 + j) ^ 2 +
          refinedSplineSample (49153 + j) * refinedSplineSample (49153 + j + 1))) =
      193673491848243132159054551452134 :=
  ((refined_cubic_energy_diff_eq 383 49153 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check383

private theorem through383 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (48257 + j) ^ 2 +
          refinedSplineSample (48257 + j) * refinedSplineSample (48257 + j + 1))) =
      1619763234081711786930026815869593 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through382]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row383]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_376 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (48257 + j) ^ 2 +
          refinedSplineSample (48257 + j) * refinedSplineSample (48257 + j + 1))) =
      1619763234081711786930026815869593 :=
  through383

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
