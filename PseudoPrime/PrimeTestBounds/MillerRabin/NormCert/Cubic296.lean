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
private theorem check296 :
    refinedCubicEnergyDiff 296 38017 128 (refinedSplineSample 38145) =
      379501006705441651494741184479825 := by
  decide_cbv

private theorem row296 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (38017 + j) ^ 2 +
          refinedSplineSample (38017 + j) * refinedSplineSample (38017 + j + 1))) =
      379501006705441651494741184479825 :=
  ((refined_cubic_energy_diff_eq 296 38017 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check296

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check297 :
    refinedCubicEnergyDiff 297 38145 128 (refinedSplineSample 38273) =
      380389825868526447896088993599226 := by
  decide_cbv

private theorem row297 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (38145 + j) ^ 2 +
          refinedSplineSample (38145 + j) * refinedSplineSample (38145 + j + 1))) =
      380389825868526447896088993599226 :=
  ((refined_cubic_energy_diff_eq 297 38145 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check297

private theorem through297 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (38017 + j) ^ 2 +
          refinedSplineSample (38017 + j) * refinedSplineSample (38017 + j + 1))) =
      759890832573968099390830178079051 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row296]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row297]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check298 :
    refinedCubicEnergyDiff 298 38273 128 (refinedSplineSample 38401) =
      381181788969565984044202883774504 := by
  decide_cbv

private theorem row298 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (38273 + j) ^ 2 +
          refinedSplineSample (38273 + j) * refinedSplineSample (38273 + j + 1))) =
      381181788969565984044202883774504 :=
  ((refined_cubic_energy_diff_eq 298 38273 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check298

private theorem through298 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (38017 + j) ^ 2 +
          refinedSplineSample (38017 + j) * refinedSplineSample (38017 + j + 1))) =
      1141072621543534083435033061853555 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through297]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row298]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check299 :
    refinedCubicEnergyDiff 299 38401 128 (refinedSplineSample 38529) =
      381876478748744283695112066464198 := by
  decide_cbv

private theorem row299 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (38401 + j) ^ 2 +
          refinedSplineSample (38401 + j) * refinedSplineSample (38401 + j + 1))) =
      381876478748744283695112066464198 :=
  ((refined_cubic_energy_diff_eq 299 38401 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check299

private theorem through299 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (38017 + j) ^ 2 +
          refinedSplineSample (38017 + j) * refinedSplineSample (38017 + j + 1))) =
      1522949100292278367130145128317753 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through298]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row299]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check300 :
    refinedCubicEnergyDiff 300 38529 128 (refinedSplineSample 38657) =
      382473503048388165474590003418605 := by
  decide_cbv

private theorem row300 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (38529 + j) ^ 2 +
          refinedSplineSample (38529 + j) * refinedSplineSample (38529 + j + 1))) =
      382473503048388165474590003418605 :=
  ((refined_cubic_energy_diff_eq 300 38529 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check300

private theorem through300 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (38017 + j) ^ 2 +
          refinedSplineSample (38017 + j) * refinedSplineSample (38017 + j + 1))) =
      1905422603340666532604735131736358 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through299]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row300]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check301 :
    refinedCubicEnergyDiff 301 38657 128 (refinedSplineSample 38785) =
      382972492717353095128916338658080 := by
  decide_cbv

private theorem row301 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (38657 + j) ^ 2 +
          refinedSplineSample (38657 + j) * refinedSplineSample (38657 + j + 1))) =
      382972492717353095128916338658080 :=
  ((refined_cubic_energy_diff_eq 301 38657 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check301

private theorem through301 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (38017 + j) ^ 2 +
          refinedSplineSample (38017 + j) * refinedSplineSample (38017 + j + 1))) =
      2288395096058019627733651470394438 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through300]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row301]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check302 :
    refinedCubicEnergyDiff 302 38785 128 (refinedSplineSample 38913) =
      383373099481255887710573831582960 := by
  decide_cbv

private theorem row302 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (38785 + j) ^ 2 +
          refinedSplineSample (38785 + j) * refinedSplineSample (38785 + j + 1))) =
      383373099481255887710573831582960 :=
  ((refined_cubic_energy_diff_eq 302 38785 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check302

private theorem through302 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (38017 + j) ^ 2 +
          refinedSplineSample (38017 + j) * refinedSplineSample (38017 + j + 1))) =
      2671768195539275515444225301977398 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through301]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row302]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check303 :
    refinedCubicEnergyDiff 303 38913 128 (refinedSplineSample 39041) =
      383674991747833112701751886396038 := by
  decide_cbv

private theorem row303 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (38913 + j) ^ 2 +
          refinedSplineSample (38913 + j) * refinedSplineSample (38913 + j + 1))) =
      383674991747833112701751886396038 :=
  ((refined_cubic_energy_diff_eq 303 38913 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check303

private theorem through303 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (38017 + j) ^ 2 +
          refinedSplineSample (38017 + j) * refinedSplineSample (38017 + j + 1))) =
      3055443187287108628145977188373436 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through302]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row303]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_296 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (38017 + j) ^ 2 +
          refinedSplineSample (38017 + j) * refinedSplineSample (38017 + j + 1))) =
      3055443187287108628145977188373436 :=
  through303

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
