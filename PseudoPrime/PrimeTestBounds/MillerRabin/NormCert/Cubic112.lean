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
private theorem check112 :
    refinedCubicEnergyDiff 112 14465 128 (refinedSplineSample 14593) =
      464912172338867579570978 := by
  decide_cbv

private theorem row112 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (14465 + j) ^ 2 +
          refinedSplineSample (14465 + j) * refinedSplineSample (14465 + j + 1))) =
      464912172338867579570978 :=
  ((refined_cubic_energy_diff_eq 112 14465 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check112

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check113 :
    refinedCubicEnergyDiff 113 14593 128 (refinedSplineSample 14721) =
      3113119841907896705553687 := by
  decide_cbv

private theorem row113 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (14593 + j) ^ 2 +
          refinedSplineSample (14593 + j) * refinedSplineSample (14593 + j + 1))) =
      3113119841907896705553687 :=
  ((refined_cubic_energy_diff_eq 113 14593 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check113

private theorem through113 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (14465 + j) ^ 2 +
          refinedSplineSample (14465 + j) * refinedSplineSample (14465 + j + 1))) =
      3578032014246764285124665 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row112]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row113]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check114 :
    refinedCubicEnergyDiff 114 14721 128 (refinedSplineSample 14849) =
      19678589162208497335480154 := by
  decide_cbv

private theorem row114 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (14721 + j) ^ 2 +
          refinedSplineSample (14721 + j) * refinedSplineSample (14721 + j + 1))) =
      19678589162208497335480154 :=
  ((refined_cubic_energy_diff_eq 114 14721 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check114

private theorem through114 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (14465 + j) ^ 2 +
          refinedSplineSample (14465 + j) * refinedSplineSample (14465 + j + 1))) =
      23256621176455261620604819 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through113]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row114]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check115 :
    refinedCubicEnergyDiff 115 14849 128 (refinedSplineSample 14977) =
      60508868642093139291653172 := by
  decide_cbv

private theorem row115 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (14849 + j) ^ 2 +
          refinedSplineSample (14849 + j) * refinedSplineSample (14849 + j + 1))) =
      60508868642093139291653172 :=
  ((refined_cubic_energy_diff_eq 115 14849 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check115

private theorem through115 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (14465 + j) ^ 2 +
          refinedSplineSample (14465 + j) * refinedSplineSample (14465 + j + 1))) =
      83765489818548400912257991 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through114]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row115]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check116 :
    refinedCubicEnergyDiff 116 14977 128 (refinedSplineSample 15105) =
      137250303463391225657173428 := by
  decide_cbv

private theorem row116 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (14977 + j) ^ 2 +
          refinedSplineSample (14977 + j) * refinedSplineSample (14977 + j + 1))) =
      137250303463391225657173428 :=
  ((refined_cubic_energy_diff_eq 116 14977 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check116

private theorem through116 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (14465 + j) ^ 2 +
          refinedSplineSample (14465 + j) * refinedSplineSample (14465 + j + 1))) =
      221015793281939626569431419 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through115]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row116]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check117 :
    refinedCubicEnergyDiff 117 15105 128 (refinedSplineSample 15233) =
      261214157870355972492478095 := by
  decide_cbv

private theorem row117 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (15105 + j) ^ 2 +
          refinedSplineSample (15105 + j) * refinedSplineSample (15105 + j + 1))) =
      261214157870355972492478095 :=
  ((refined_cubic_energy_diff_eq 117 15105 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check117

private theorem through117 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (14465 + j) ^ 2 +
          refinedSplineSample (14465 + j) * refinedSplineSample (14465 + j + 1))) =
      482229951152295599061909514 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through116]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row117]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check118 :
    refinedCubicEnergyDiff 118 15233 128 (refinedSplineSample 15361) =
      441235745732503654598641984 := by
  decide_cbv

private theorem row118 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (15233 + j) ^ 2 +
          refinedSplineSample (15233 + j) * refinedSplineSample (15233 + j + 1))) =
      441235745732503654598641984 :=
  ((refined_cubic_energy_diff_eq 118 15233 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check118

private theorem through118 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (14465 + j) ^ 2 +
          refinedSplineSample (14465 + j) * refinedSplineSample (14465 + j + 1))) =
      923465696884799253660551498 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through117]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row118]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check119 :
    refinedCubicEnergyDiff 119 15361 128 (refinedSplineSample 15489) =
      681378167712644058208822755 := by
  decide_cbv

private theorem row119 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (15361 + j) ^ 2 +
          refinedSplineSample (15361 + j) * refinedSplineSample (15361 + j + 1))) =
      681378167712644058208822755 :=
  ((refined_cubic_energy_diff_eq 119 15361 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check119

private theorem through119 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (14465 + j) ^ 2 +
          refinedSplineSample (14465 + j) * refinedSplineSample (14465 + j + 1))) =
      1604843864597443311869374253 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through118]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row119]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_112 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (14465 + j) ^ 2 +
          refinedSplineSample (14465 + j) * refinedSplineSample (14465 + j + 1))) =
      1604843864597443311869374253 :=
  through119

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
