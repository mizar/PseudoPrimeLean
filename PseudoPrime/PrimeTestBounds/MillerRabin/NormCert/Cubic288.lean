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
private theorem check288 :
    refinedCubicEnergyDiff 288 36993 128 (refinedSplineSample 37121) =
      368963911164217680370060404141428 := by
  decide_cbv

private theorem row288 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (36993 + j) ^ 2 +
          refinedSplineSample (36993 + j) * refinedSplineSample (36993 + j + 1))) =
      368963911164217680370060404141428 :=
  ((refined_cubic_energy_diff_eq 288 36993 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check288

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check289 :
    refinedCubicEnergyDiff 289 37121 128 (refinedSplineSample 37249) =
      370608667232752304980108774013082 := by
  decide_cbv

private theorem row289 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (37121 + j) ^ 2 +
          refinedSplineSample (37121 + j) * refinedSplineSample (37121 + j + 1))) =
      370608667232752304980108774013082 :=
  ((refined_cubic_energy_diff_eq 289 37121 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check289

private theorem through289 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (36993 + j) ^ 2 +
          refinedSplineSample (36993 + j) * refinedSplineSample (36993 + j + 1))) =
      739572578396969985350169178154510 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row288]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row289]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check290 :
    refinedCubicEnergyDiff 290 37249 128 (refinedSplineSample 37377) =
      372161170816880656016502792922274 := by
  decide_cbv

private theorem row290 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (37249 + j) ^ 2 +
          refinedSplineSample (37249 + j) * refinedSplineSample (37249 + j + 1))) =
      372161170816880656016502792922274 :=
  ((refined_cubic_energy_diff_eq 290 37249 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check290

private theorem through290 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (36993 + j) ^ 2 +
          refinedSplineSample (36993 + j) * refinedSplineSample (36993 + j + 1))) =
      1111733749213850641366671971076784 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through289]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row290]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check291 :
    refinedCubicEnergyDiff 291 37377 128 (refinedSplineSample 37505) =
      373620669926145215007985764772737 := by
  decide_cbv

private theorem row291 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (37377 + j) ^ 2 +
          refinedSplineSample (37377 + j) * refinedSplineSample (37377 + j + 1))) =
      373620669926145215007985764772737 :=
  ((refined_cubic_energy_diff_eq 291 37377 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check291

private theorem through291 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (36993 + j) ^ 2 +
          refinedSplineSample (36993 + j) * refinedSplineSample (36993 + j + 1))) =
      1485354419139995856374657735849521 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through290]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row291]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check292 :
    refinedCubicEnergyDiff 292 37505 128 (refinedSplineSample 37633) =
      374986487301608052233974656018125 := by
  decide_cbv

private theorem row292 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (37505 + j) ^ 2 +
          refinedSplineSample (37505 + j) * refinedSplineSample (37505 + j + 1))) =
      374986487301608052233974656018125 :=
  ((refined_cubic_energy_diff_eq 292 37505 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check292

private theorem through292 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (36993 + j) ^ 2 +
          refinedSplineSample (36993 + j) * refinedSplineSample (36993 + j + 1))) =
      1860340906441603908608632391867646 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through291]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row292]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check293 :
    refinedCubicEnergyDiff 293 37633 128 (refinedSplineSample 37761) =
      376257994079613161082087506996347 := by
  decide_cbv

private theorem row293 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (37633 + j) ^ 2 +
          refinedSplineSample (37633 + j) * refinedSplineSample (37633 + j + 1))) =
      376257994079613161082087506996347 :=
  ((refined_cubic_energy_diff_eq 293 37633 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check293

private theorem through293 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (36993 + j) ^ 2 +
          refinedSplineSample (36993 + j) * refinedSplineSample (36993 + j + 1))) =
      2236598900521217069690719898863993 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through292]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row293]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check294 :
    refinedCubicEnergyDiff 294 37761 128 (refinedSplineSample 37889) =
      377434603282475067476390307105466 := by
  decide_cbv

private theorem row294 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (37761 + j) ^ 2 +
          refinedSplineSample (37761 + j) * refinedSplineSample (37761 + j + 1))) =
      377434603282475067476390307105466 :=
  ((refined_cubic_energy_diff_eq 294 37761 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check294

private theorem through294 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (36993 + j) ^ 2 +
          refinedSplineSample (36993 + j) * refinedSplineSample (36993 + j + 1))) =
      2614033503803692137167110205969459 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through293]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row294]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check295 :
    refinedCubicEnergyDiff 295 37889 128 (refinedSplineSample 38017) =
      378515775274981792650736279829583 := by
  decide_cbv

private theorem row295 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (37889 + j) ^ 2 +
          refinedSplineSample (37889 + j) * refinedSplineSample (37889 + j + 1))) =
      378515775274981792650736279829583 :=
  ((refined_cubic_energy_diff_eq 295 37889 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check295

private theorem through295 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (36993 + j) ^ 2 +
          refinedSplineSample (36993 + j) * refinedSplineSample (36993 + j + 1))) =
      2992549279078673929817846485799042 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through294]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row295]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_288 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (36993 + j) ^ 2 +
          refinedSplineSample (36993 + j) * refinedSplineSample (36993 + j + 1))) =
      2992549279078673929817846485799042 :=
  through295

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
