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
private theorem check168 :
    refinedCubicEnergyDiff 168 21633 128 (refinedSplineSample 21761) =
      537398730969811640788878954322 := by
  decide_cbv

private theorem row168 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (21633 + j) ^ 2 +
          refinedSplineSample (21633 + j) * refinedSplineSample (21633 + j + 1))) =
      537398730969811640788878954322 :=
  ((refined_cubic_energy_diff_eq 168 21633 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check168

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check169 :
    refinedCubicEnergyDiff 169 21761 128 (refinedSplineSample 21889) =
      735144396050754115890797649180 := by
  decide_cbv

private theorem row169 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (21761 + j) ^ 2 +
          refinedSplineSample (21761 + j) * refinedSplineSample (21761 + j + 1))) =
      735144396050754115890797649180 :=
  ((refined_cubic_energy_diff_eq 169 21761 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check169

private theorem through169 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (21633 + j) ^ 2 +
          refinedSplineSample (21633 + j) * refinedSplineSample (21633 + j + 1))) =
      1272543127020565756679676603502 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row168]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row169]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check170 :
    refinedCubicEnergyDiff 170 21889 128 (refinedSplineSample 22017) =
      978614703713779675774080121118 := by
  decide_cbv

private theorem row170 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (21889 + j) ^ 2 +
          refinedSplineSample (21889 + j) * refinedSplineSample (21889 + j + 1))) =
      978614703713779675774080121118 :=
  ((refined_cubic_energy_diff_eq 170 21889 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check170

private theorem through170 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (21633 + j) ^ 2 +
          refinedSplineSample (21633 + j) * refinedSplineSample (21633 + j + 1))) =
      2251157830734345432453756724620 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through169]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row170]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check171 :
    refinedCubicEnergyDiff 171 22017 128 (refinedSplineSample 22145) =
      1273487242651029015992803471951 := by
  decide_cbv

private theorem row171 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (22017 + j) ^ 2 +
          refinedSplineSample (22017 + j) * refinedSplineSample (22017 + j + 1))) =
      1273487242651029015992803471951 :=
  ((refined_cubic_energy_diff_eq 171 22017 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check171

private theorem through171 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (21633 + j) ^ 2 +
          refinedSplineSample (21633 + j) * refinedSplineSample (21633 + j + 1))) =
      3524645073385374448446560196571 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through170]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row171]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check172 :
    refinedCubicEnergyDiff 172 22145 128 (refinedSplineSample 22273) =
      1625557019252434548298481065698 := by
  decide_cbv

private theorem row172 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (22145 + j) ^ 2 +
          refinedSplineSample (22145 + j) * refinedSplineSample (22145 + j + 1))) =
      1625557019252434548298481065698 :=
  ((refined_cubic_energy_diff_eq 172 22145 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check172

private theorem through172 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (21633 + j) ^ 2 +
          refinedSplineSample (21633 + j) * refinedSplineSample (21633 + j + 1))) =
      5150202092637808996745041262269 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through171]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row172]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check173 :
    refinedCubicEnergyDiff 173 22273 128 (refinedSplineSample 22401) =
      2040644349090175327307980937248 := by
  decide_cbv

private theorem row173 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (22273 + j) ^ 2 +
          refinedSplineSample (22273 + j) * refinedSplineSample (22273 + j + 1))) =
      2040644349090175327307980937248 :=
  ((refined_cubic_energy_diff_eq 173 22273 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check173

private theorem through173 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (21633 + j) ^ 2 +
          refinedSplineSample (21633 + j) * refinedSplineSample (21633 + j + 1))) =
      7190846441727984324053022199517 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through172]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row173]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check174 :
    refinedCubicEnergyDiff 174 22401 128 (refinedSplineSample 22529) =
      2524568490636509246143877942137 := by
  decide_cbv

private theorem row174 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (22401 + j) ^ 2 +
          refinedSplineSample (22401 + j) * refinedSplineSample (22401 + j + 1))) =
      2524568490636509246143877942137 :=
  ((refined_cubic_energy_diff_eq 174 22401 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check174

private theorem through174 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (21633 + j) ^ 2 +
          refinedSplineSample (21633 + j) * refinedSplineSample (21633 + j + 1))) =
      9715414932364493570196900141654 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through173]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row174]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check175 :
    refinedCubicEnergyDiff 175 22529 128 (refinedSplineSample 22657) =
      3083106658829058185770840076692 := by
  decide_cbv

private theorem row175 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (22529 + j) ^ 2 +
          refinedSplineSample (22529 + j) * refinedSplineSample (22529 + j + 1))) =
      3083106658829058185770840076692 :=
  ((refined_cubic_energy_diff_eq 175 22529 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check175

private theorem through175 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (21633 + j) ^ 2 +
          refinedSplineSample (21633 + j) * refinedSplineSample (21633 + j + 1))) =
      12798521591193551755967740218346 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through174]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row175]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_168 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (21633 + j) ^ 2 +
          refinedSplineSample (21633 + j) * refinedSplineSample (21633 + j + 1))) =
      12798521591193551755967740218346 :=
  through175

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
