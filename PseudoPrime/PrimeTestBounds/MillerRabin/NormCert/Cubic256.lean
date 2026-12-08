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
private theorem check256 :
    refinedCubicEnergyDiff 256 32897 128 (refinedSplineSample 33025) =
      274571105490734003490702734904638 := by
  decide_cbv

private theorem row256 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (32897 + j) ^ 2 +
          refinedSplineSample (32897 + j) * refinedSplineSample (32897 + j + 1))) =
      274571105490734003490702734904638 :=
  ((refined_cubic_energy_diff_eq 256 32897 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check256

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check257 :
    refinedCubicEnergyDiff 257 33025 128 (refinedSplineSample 33153) =
      278494685250123197204737656693974 := by
  decide_cbv

private theorem row257 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (33025 + j) ^ 2 +
          refinedSplineSample (33025 + j) * refinedSplineSample (33025 + j + 1))) =
      278494685250123197204737656693974 :=
  ((refined_cubic_energy_diff_eq 257 33025 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check257

private theorem through257 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (32897 + j) ^ 2 +
          refinedSplineSample (32897 + j) * refinedSplineSample (32897 + j + 1))) =
      553065790740857200695440391598612 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row256]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row257]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check258 :
    refinedCubicEnergyDiff 258 33153 128 (refinedSplineSample 33281) =
      282373724368048936913891287226270 := by
  decide_cbv

private theorem row258 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (33153 + j) ^ 2 +
          refinedSplineSample (33153 + j) * refinedSplineSample (33153 + j + 1))) =
      282373724368048936913891287226270 :=
  ((refined_cubic_energy_diff_eq 258 33153 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check258

private theorem through258 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (32897 + j) ^ 2 +
          refinedSplineSample (32897 + j) * refinedSplineSample (32897 + j + 1))) =
      835439515108906137609331678824882 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through257]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row258]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check259 :
    refinedCubicEnergyDiff 259 33281 128 (refinedSplineSample 33409) =
      286206064242794163158238965116164 := by
  decide_cbv

private theorem row259 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (33281 + j) ^ 2 +
          refinedSplineSample (33281 + j) * refinedSplineSample (33281 + j + 1))) =
      286206064242794163158238965116164 :=
  ((refined_cubic_energy_diff_eq 259 33281 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check259

private theorem through259 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (32897 + j) ^ 2 +
          refinedSplineSample (32897 + j) * refinedSplineSample (32897 + j + 1))) =
      1121645579351700300767570643941046 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through258]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row259]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check260 :
    refinedCubicEnergyDiff 260 33409 128 (refinedSplineSample 33537) =
      289989598854836907965439869602895 := by
  decide_cbv

private theorem row260 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (33409 + j) ^ 2 +
          refinedSplineSample (33409 + j) * refinedSplineSample (33409 + j + 1))) =
      289989598854836907965439869602895 :=
  ((refined_cubic_energy_diff_eq 260 33409 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check260

private theorem through260 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (32897 + j) ^ 2 +
          refinedSplineSample (32897 + j) * refinedSplineSample (32897 + j + 1))) =
      1411635178206537208733010513543941 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through259]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row260]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check261 :
    refinedCubicEnergyDiff 261 33537 128 (refinedSplineSample 33665) =
      293722292502463121090662685804738 := by
  decide_cbv

private theorem row261 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (33537 + j) ^ 2 +
          refinedSplineSample (33537 + j) * refinedSplineSample (33537 + j + 1))) =
      293722292502463121090662685804738 :=
  ((refined_cubic_energy_diff_eq 261 33537 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check261

private theorem through261 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (32897 + j) ^ 2 +
          refinedSplineSample (32897 + j) * refinedSplineSample (32897 + j + 1))) =
      1705357470709000329823673199348679 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through260]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row261]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check262 :
    refinedCubicEnergyDiff 262 33665 128 (refinedSplineSample 33793) =
      297402153080856142114084338701387 := by
  decide_cbv

private theorem row262 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (33665 + j) ^ 2 +
          refinedSplineSample (33665 + j) * refinedSplineSample (33665 + j + 1))) =
      297402153080856142114084338701387 :=
  ((refined_cubic_energy_diff_eq 262 33665 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check262

private theorem through262 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (32897 + j) ^ 2 +
          refinedSplineSample (32897 + j) * refinedSplineSample (32897 + j + 1))) =
      2002759623789856471937757538050066 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through261]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row262]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check263 :
    refinedCubicEnergyDiff 263 33793 128 (refinedSplineSample 33921) =
      301027243602198717376665847196791 := by
  decide_cbv

private theorem row263 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (33793 + j) ^ 2 +
          refinedSplineSample (33793 + j) * refinedSplineSample (33793 + j + 1))) =
      301027243602198717376665847196791 :=
  ((refined_cubic_energy_diff_eq 263 33793 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check263

private theorem through263 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (32897 + j) ^ 2 +
          refinedSplineSample (32897 + j) * refinedSplineSample (32897 + j + 1))) =
      2303786867392055189314423385246857 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through262]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row263]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_256 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (32897 + j) ^ 2 +
          refinedSplineSample (32897 + j) * refinedSplineSample (32897 + j + 1))) =
      2303786867392055189314423385246857 :=
  through263

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
