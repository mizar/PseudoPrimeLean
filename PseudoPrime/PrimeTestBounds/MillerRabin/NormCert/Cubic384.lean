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
private theorem check384 :
    refinedCubicEnergyDiff 384 49281 128 (refinedSplineSample 49409) =
      191270463497634344303880970616958 := by
  decide_cbv

private theorem row384 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (49281 + j) ^ 2 +
          refinedSplineSample (49281 + j) * refinedSplineSample (49281 + j + 1))) =
      191270463497634344303880970616958 :=
  ((refined_cubic_energy_diff_eq 384 49281 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check384

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check385 :
    refinedCubicEnergyDiff 385 49409 128 (refinedSplineSample 49537) =
      188901506217619010810613198670773 := by
  decide_cbv

private theorem row385 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (49409 + j) ^ 2 +
          refinedSplineSample (49409 + j) * refinedSplineSample (49409 + j + 1))) =
      188901506217619010810613198670773 :=
  ((refined_cubic_energy_diff_eq 385 49409 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check385

private theorem through385 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (49281 + j) ^ 2 +
          refinedSplineSample (49281 + j) * refinedSplineSample (49281 + j + 1))) =
      380171969715253355114494169287731 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row384]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row385]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check386 :
    refinedCubicEnergyDiff 386 49537 128 (refinedSplineSample 49665) =
      186565489172949956231194400588265 := by
  decide_cbv

private theorem row386 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (49537 + j) ^ 2 +
          refinedSplineSample (49537 + j) * refinedSplineSample (49537 + j + 1))) =
      186565489172949956231194400588265 :=
  ((refined_cubic_energy_diff_eq 386 49537 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check386

private theorem through386 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (49281 + j) ^ 2 +
          refinedSplineSample (49281 + j) * refinedSplineSample (49281 + j + 1))) =
      566737458888203311345688569875996 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through385]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row386]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check387 :
    refinedCubicEnergyDiff 387 49665 128 (refinedSplineSample 49793) =
      184261302580754195841716087065020 := by
  decide_cbv

private theorem row387 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (49665 + j) ^ 2 +
          refinedSplineSample (49665 + j) * refinedSplineSample (49665 + j + 1))) =
      184261302580754195841716087065020 :=
  ((refined_cubic_energy_diff_eq 387 49665 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check387

private theorem through387 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (49281 + j) ^ 2 +
          refinedSplineSample (49281 + j) * refinedSplineSample (49281 + j + 1))) =
      750998761468957507187404656941016 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through386]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row387]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check388 :
    refinedCubicEnergyDiff 388 49793 128 (refinedSplineSample 49921) =
      181987855255750685423761034822245 := by
  decide_cbv

private theorem row388 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (49793 + j) ^ 2 +
          refinedSplineSample (49793 + j) * refinedSplineSample (49793 + j + 1))) =
      181987855255750685423761034822245 :=
  ((refined_cubic_energy_diff_eq 388 49793 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check388

private theorem through388 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (49281 + j) ^ 2 +
          refinedSplineSample (49281 + j) * refinedSplineSample (49281 + j + 1))) =
      932986616724708192611165691763261 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through387]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row388]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check389 :
    refinedCubicEnergyDiff 389 49921 128 (refinedSplineSample 50049) =
      179744084408288892090320466984884 := by
  decide_cbv

private theorem row389 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (49921 + j) ^ 2 +
          refinedSplineSample (49921 + j) * refinedSplineSample (49921 + j + 1))) =
      179744084408288892090320466984884 :=
  ((refined_cubic_energy_diff_eq 389 49921 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check389

private theorem through389 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (49281 + j) ^ 2 +
          refinedSplineSample (49281 + j) * refinedSplineSample (49281 + j + 1))) =
      1112730701132997084701486158748145 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through388]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row389]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check390 :
    refinedCubicEnergyDiff 390 50049 128 (refinedSplineSample 50177) =
      177528982625232122261970910925409 := by
  decide_cbv

private theorem row390 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (50049 + j) ^ 2 +
          refinedSplineSample (50049 + j) * refinedSplineSample (50049 + j + 1))) =
      177528982625232122261970910925409 :=
  ((refined_cubic_energy_diff_eq 390 50049 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check390

private theorem through390 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (49281 + j) ^ 2 +
          refinedSplineSample (49281 + j) * refinedSplineSample (49281 + j + 1))) =
      1290259683758229206963457069673554 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through389]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row390]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check391 :
    refinedCubicEnergyDiff 391 50177 128 (refinedSplineSample 50305) =
      175341610770468386793078247005001 := by
  decide_cbv

private theorem row391 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (50177 + j) ^ 2 +
          refinedSplineSample (50177 + j) * refinedSplineSample (50177 + j + 1))) =
      175341610770468386793078247005001 :=
  ((refined_cubic_energy_diff_eq 391 50177 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check391

private theorem through391 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (49281 + j) ^ 2 +
          refinedSplineSample (49281 + j) * refinedSplineSample (49281 + j + 1))) =
      1465601294528697593756535316678555 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through390]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row391]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_384 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (49281 + j) ^ 2 +
          refinedSplineSample (49281 + j) * refinedSplineSample (49281 + j + 1))) =
      1465601294528697593756535316678555 :=
  through391

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
