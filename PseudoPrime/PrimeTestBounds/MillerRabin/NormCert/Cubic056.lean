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
private theorem check56 :
    refinedCubicEnergyDiff 56 7297 128 (refinedSplineSample 7425) = 9801016178746822298574 := by
  decide_cbv

private theorem row56 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (7297 + j) ^ 2 +
          refinedSplineSample (7297 + j) * refinedSplineSample (7297 + j + 1))) =
      9801016178746822298574 :=
  ((refined_cubic_energy_diff_eq 56 7297 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check56

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check57 :
    refinedCubicEnergyDiff 57 7425 128 (refinedSplineSample 7553) = 16048210307947760761821 := by
  decide_cbv

private theorem row57 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (7425 + j) ^ 2 +
          refinedSplineSample (7425 + j) * refinedSplineSample (7425 + j + 1))) =
      16048210307947760761821 :=
  ((refined_cubic_energy_diff_eq 57 7425 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check57

private theorem through57 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (7297 + j) ^ 2 +
          refinedSplineSample (7297 + j) * refinedSplineSample (7297 + j + 1))) =
      25849226486694583060395 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row56]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row57]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check58 :
    refinedCubicEnergyDiff 58 7553 128 (refinedSplineSample 7681) = 25340304976455315816733 := by
  decide_cbv

private theorem row58 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (7553 + j) ^ 2 +
          refinedSplineSample (7553 + j) * refinedSplineSample (7553 + j + 1))) =
      25340304976455315816733 :=
  ((refined_cubic_energy_diff_eq 58 7553 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check58

private theorem through58 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (7297 + j) ^ 2 +
          refinedSplineSample (7297 + j) * refinedSplineSample (7297 + j + 1))) =
      51189531463149898877128 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through57]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row58]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check59 :
    refinedCubicEnergyDiff 59 7681 128 (refinedSplineSample 7809) = 33995643775367102100405 := by
  decide_cbv

private theorem row59 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (7681 + j) ^ 2 +
          refinedSplineSample (7681 + j) * refinedSplineSample (7681 + j + 1))) =
      33995643775367102100405 :=
  ((refined_cubic_energy_diff_eq 59 7681 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check59

private theorem through59 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (7297 + j) ^ 2 +
          refinedSplineSample (7297 + j) * refinedSplineSample (7297 + j + 1))) =
      85185175238517000977533 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through58]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row59]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check60 :
    refinedCubicEnergyDiff 60 7809 128 (refinedSplineSample 7937) = 41897940781424261752079 := by
  decide_cbv

private theorem row60 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (7809 + j) ^ 2 +
          refinedSplineSample (7809 + j) * refinedSplineSample (7809 + j + 1))) =
      41897940781424261752079 :=
  ((refined_cubic_energy_diff_eq 60 7809 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check60

private theorem through60 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (7297 + j) ^ 2 +
          refinedSplineSample (7297 + j) * refinedSplineSample (7297 + j + 1))) =
      127083116019941262729612 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through59]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row60]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check61 :
    refinedCubicEnergyDiff 61 7937 128 (refinedSplineSample 8065) = 41613859959119952380654 := by
  decide_cbv

private theorem row61 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (7937 + j) ^ 2 +
          refinedSplineSample (7937 + j) * refinedSplineSample (7937 + j + 1))) =
      41613859959119952380654 :=
  ((refined_cubic_energy_diff_eq 61 7937 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check61

private theorem through61 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (7297 + j) ^ 2 +
          refinedSplineSample (7297 + j) * refinedSplineSample (7297 + j + 1))) =
      168696975979061215110266 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through60]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row61]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check62 :
    refinedCubicEnergyDiff 62 8065 128 (refinedSplineSample 8193) = 34421633857265780764277 := by
  decide_cbv

private theorem row62 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (8065 + j) ^ 2 +
          refinedSplineSample (8065 + j) * refinedSplineSample (8065 + j + 1))) =
      34421633857265780764277 :=
  ((refined_cubic_energy_diff_eq 62 8065 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check62

private theorem through62 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (7297 + j) ^ 2 +
          refinedSplineSample (7297 + j) * refinedSplineSample (7297 + j + 1))) =
      203118609836326995874543 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through61]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row62]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check63 :
    refinedCubicEnergyDiff 63 8193 128 (refinedSplineSample 8321) = 21406018219436817831839 := by
  decide_cbv

private theorem row63 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (8193 + j) ^ 2 +
          refinedSplineSample (8193 + j) * refinedSplineSample (8193 + j + 1))) =
      21406018219436817831839 :=
  ((refined_cubic_energy_diff_eq 63 8193 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check63

private theorem through63 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (7297 + j) ^ 2 +
          refinedSplineSample (7297 + j) * refinedSplineSample (7297 + j + 1))) =
      224524628055763813706382 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through62]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row63]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_56 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (7297 + j) ^ 2 +
          refinedSplineSample (7297 + j) * refinedSplineSample (7297 + j + 1))) =
      224524628055763813706382 :=
  through63

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
