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
private theorem check424 :
    refinedCubicEnergyDiff 424 54401 128 (refinedSplineSample 54529) =
      116165664439728536792121311236081 := by
  decide_cbv

private theorem row424 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (54401 + j) ^ 2 +
          refinedSplineSample (54401 + j) * refinedSplineSample (54401 + j + 1))) =
      116165664439728536792121311236081 :=
  ((refined_cubic_energy_diff_eq 424 54401 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check424

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check425 :
    refinedCubicEnergyDiff 425 54529 128 (refinedSplineSample 54657) =
      114723262235577043375431656769601 := by
  decide_cbv

private theorem row425 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (54529 + j) ^ 2 +
          refinedSplineSample (54529 + j) * refinedSplineSample (54529 + j + 1))) =
      114723262235577043375431656769601 :=
  ((refined_cubic_energy_diff_eq 425 54529 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check425

private theorem through425 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (54401 + j) ^ 2 +
          refinedSplineSample (54401 + j) * refinedSplineSample (54401 + j + 1))) =
      230888926675305580167552968005682 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row424]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row425]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check426 :
    refinedCubicEnergyDiff 426 54657 128 (refinedSplineSample 54785) =
      113298647912840837976116876190971 := by
  decide_cbv

private theorem row426 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (54657 + j) ^ 2 +
          refinedSplineSample (54657 + j) * refinedSplineSample (54657 + j + 1))) =
      113298647912840837976116876190971 :=
  ((refined_cubic_energy_diff_eq 426 54657 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check426

private theorem through426 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (54401 + j) ^ 2 +
          refinedSplineSample (54401 + j) * refinedSplineSample (54401 + j + 1))) =
      344187574588146418143669844196653 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through425]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row426]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check427 :
    refinedCubicEnergyDiff 427 54785 128 (refinedSplineSample 54913) =
      111891606851974164104369300379052 := by
  decide_cbv

private theorem row427 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (54785 + j) ^ 2 +
          refinedSplineSample (54785 + j) * refinedSplineSample (54785 + j + 1))) =
      111891606851974164104369300379052 :=
  ((refined_cubic_energy_diff_eq 427 54785 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check427

private theorem through427 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (54401 + j) ^ 2 +
          refinedSplineSample (54401 + j) * refinedSplineSample (54401 + j + 1))) =
      456079181440120582248039144575705 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through426]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row427]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check428 :
    refinedCubicEnergyDiff 428 54913 128 (refinedSplineSample 55041) =
      110501935266956692679918262873624 := by
  decide_cbv

private theorem row428 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (54913 + j) ^ 2 +
          refinedSplineSample (54913 + j) * refinedSplineSample (54913 + j + 1))) =
      110501935266956692679918262873624 :=
  ((refined_cubic_energy_diff_eq 428 54913 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check428

private theorem through428 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (54401 + j) ^ 2 +
          refinedSplineSample (54401 + j) * refinedSplineSample (54401 + j + 1))) =
      566581116707077274927957407449329 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through427]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row428]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check429 :
    refinedCubicEnergyDiff 429 55041 128 (refinedSplineSample 55169) =
      109129438887889638667953660136630 := by
  decide_cbv

private theorem row429 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (55041 + j) ^ 2 +
          refinedSplineSample (55041 + j) * refinedSplineSample (55041 + j + 1))) =
      109129438887889638667953660136630 :=
  ((refined_cubic_energy_diff_eq 429 55041 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check429

private theorem through429 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (54401 + j) ^ 2 +
          refinedSplineSample (54401 + j) * refinedSplineSample (54401 + j + 1))) =
      675710555594966913595911067585959 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through428]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row429]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check430 :
    refinedCubicEnergyDiff 430 55169 128 (refinedSplineSample 55297) =
      107773929668225474086564793454784 := by
  decide_cbv

private theorem row430 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (55169 + j) ^ 2 +
          refinedSplineSample (55169 + j) * refinedSplineSample (55169 + j + 1))) =
      107773929668225474086564793454784 :=
  ((refined_cubic_energy_diff_eq 430 55169 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check430

private theorem through430 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (54401 + j) ^ 2 +
          refinedSplineSample (54401 + j) * refinedSplineSample (54401 + j + 1))) =
      783484485263192387682475861040743 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through429]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row430]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check431 :
    refinedCubicEnergyDiff 431 55297 128 (refinedSplineSample 55425) =
      106435219478480512984758648804380 := by
  decide_cbv

private theorem row431 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (55297 + j) ^ 2 +
          refinedSplineSample (55297 + j) * refinedSplineSample (55297 + j + 1))) =
      106435219478480512984758648804380 :=
  ((refined_cubic_energy_diff_eq 431 55297 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check431

private theorem through431 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (54401 + j) ^ 2 +
          refinedSplineSample (54401 + j) * refinedSplineSample (54401 + j + 1))) =
      889919704741672900667234509845123 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through430]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row431]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_424 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (54401 + j) ^ 2 +
          refinedSplineSample (54401 + j) * refinedSplineSample (54401 + j + 1))) =
      889919704741672900667234509845123 :=
  through431

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
