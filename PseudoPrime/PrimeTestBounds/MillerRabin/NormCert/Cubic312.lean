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
private theorem check312 :
    refinedCubicEnergyDiff 312 40065 128 (refinedSplineSample 40193) =
      381904075137201378792670179016471 := by
  decide_cbv

private theorem row312 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (40065 + j) ^ 2 +
          refinedSplineSample (40065 + j) * refinedSplineSample (40065 + j + 1))) =
      381904075137201378792670179016471 :=
  ((refined_cubic_energy_diff_eq 312 40065 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check312

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check313 :
    refinedCubicEnergyDiff 313 40193 128 (refinedSplineSample 40321) =
      381204495681730165825822597381776 := by
  decide_cbv

private theorem row313 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (40193 + j) ^ 2 +
          refinedSplineSample (40193 + j) * refinedSplineSample (40193 + j + 1))) =
      381204495681730165825822597381776 :=
  ((refined_cubic_energy_diff_eq 313 40193 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check313

private theorem through313 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (40065 + j) ^ 2 +
          refinedSplineSample (40065 + j) * refinedSplineSample (40065 + j + 1))) =
      763108570818931544618492776398247 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row312]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row313]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check314 :
    refinedCubicEnergyDiff 314 40321 128 (refinedSplineSample 40449) =
      380403777871661708544259995585498 := by
  decide_cbv

private theorem row314 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (40321 + j) ^ 2 +
          refinedSplineSample (40321 + j) * refinedSplineSample (40321 + j + 1))) =
      380403777871661708544259995585498 :=
  ((refined_cubic_energy_diff_eq 314 40321 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check314

private theorem through314 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (40065 + j) ^ 2 +
          refinedSplineSample (40065 + j) * refinedSplineSample (40065 + j + 1))) =
      1143512348690593253162752771983745 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through313]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row314]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check315 :
    refinedCubicEnergyDiff 315 40449 128 (refinedSplineSample 40577) =
      379501882809101964218017267401396 := by
  decide_cbv

private theorem row315 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (40449 + j) ^ 2 +
          refinedSplineSample (40449 + j) * refinedSplineSample (40449 + j + 1))) =
      379501882809101964218017267401396 :=
  ((refined_cubic_energy_diff_eq 315 40449 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check315

private theorem through315 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (40065 + j) ^ 2 +
          refinedSplineSample (40065 + j) * refinedSplineSample (40065 + j + 1))) =
      1523014231499695217380770039385141 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through314]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row315]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check316 :
    refinedCubicEnergyDiff 316 40577 128 (refinedSplineSample 40705) =
      378498848287810016088613993052306 := by
  decide_cbv

private theorem row316 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (40577 + j) ^ 2 +
          refinedSplineSample (40577 + j) * refinedSplineSample (40577 + j + 1))) =
      378498848287810016088613993052306 :=
  ((refined_cubic_energy_diff_eq 316 40577 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check316

private theorem through316 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (40065 + j) ^ 2 +
          refinedSplineSample (40065 + j) * refinedSplineSample (40065 + j + 1))) =
      1901513079787505233469384032437447 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through315]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row316]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check317 :
    refinedCubicEnergyDiff 317 40705 128 (refinedSplineSample 40833) =
      377394791036780944336629621339870 := by
  decide_cbv

private theorem row317 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (40705 + j) ^ 2 +
          refinedSplineSample (40705 + j) * refinedSplineSample (40705 + j + 1))) =
      377394791036780944336629621339870 :=
  ((refined_cubic_energy_diff_eq 317 40705 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check317

private theorem through317 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (40065 + j) ^ 2 +
          refinedSplineSample (40065 + j) * refinedSplineSample (40065 + j + 1))) =
      2278907870824286177806013653777317 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through316]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row317]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check318 :
    refinedCubicEnergyDiff 318 40833 128 (refinedSplineSample 40961) =
      376189900103961106207619351680032 := by
  decide_cbv

private theorem row318 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (40833 + j) ^ 2 +
          refinedSplineSample (40833 + j) * refinedSplineSample (40833 + j + 1))) =
      376189900103961106207619351680032 :=
  ((refined_cubic_energy_diff_eq 318 40833 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check318

private theorem through318 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (40065 + j) ^ 2 +
          refinedSplineSample (40065 + j) * refinedSplineSample (40065 + j + 1))) =
      2655097770928247284013633005457349 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through317]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row318]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check319 :
    refinedCubicEnergyDiff 319 40961 128 (refinedSplineSample 41089) =
      374884516454567859459687666372654 := by
  decide_cbv

private theorem row319 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (40961 + j) ^ 2 +
          refinedSplineSample (40961 + j) * refinedSplineSample (40961 + j + 1))) =
      374884516454567859459687666372654 :=
  ((refined_cubic_energy_diff_eq 319 40961 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check319

private theorem through319 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (40065 + j) ^ 2 +
          refinedSplineSample (40065 + j) * refinedSplineSample (40065 + j + 1))) =
      3029982287382815143473320671830003 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through318]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row319]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_312 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (40065 + j) ^ 2 +
          refinedSplineSample (40065 + j) * refinedSplineSample (40065 + j + 1))) =
      3029982287382815143473320671830003 :=
  through319

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
