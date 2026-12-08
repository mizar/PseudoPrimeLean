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
private theorem check328 :
    refinedCubicEnergyDiff 328 42113 128 (refinedSplineSample 42241) =
      358728031769464236930729884503592 := by
  decide_cbv

private theorem row328 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (42113 + j) ^ 2 +
          refinedSplineSample (42113 + j) * refinedSplineSample (42113 + j + 1))) =
      358728031769464236930729884503592 :=
  ((refined_cubic_energy_diff_eq 328 42113 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check328

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check329 :
    refinedCubicEnergyDiff 329 42241 128 (refinedSplineSample 42369) =
      356464442942613674359400411556086 := by
  decide_cbv

private theorem row329 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (42241 + j) ^ 2 +
          refinedSplineSample (42241 + j) * refinedSplineSample (42241 + j + 1))) =
      356464442942613674359400411556086 :=
  ((refined_cubic_energy_diff_eq 329 42241 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check329

private theorem through329 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (42113 + j) ^ 2 +
          refinedSplineSample (42113 + j) * refinedSplineSample (42113 + j + 1))) =
      715192474712077911290130296059678 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row328]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row329]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check330 :
    refinedCubicEnergyDiff 330 42369 128 (refinedSplineSample 42497) =
      354113471723873406040106571002009 := by
  decide_cbv

private theorem row330 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (42369 + j) ^ 2 +
          refinedSplineSample (42369 + j) * refinedSplineSample (42369 + j + 1))) =
      354113471723873406040106571002009 :=
  ((refined_cubic_energy_diff_eq 330 42369 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check330

private theorem through330 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (42113 + j) ^ 2 +
          refinedSplineSample (42113 + j) * refinedSplineSample (42113 + j + 1))) =
      1069305946435951317330236867061687 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through329]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row330]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check331 :
    refinedCubicEnergyDiff 331 42497 128 (refinedSplineSample 42625) =
      351677445963629701000820304616089 := by
  decide_cbv

private theorem row331 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (42497 + j) ^ 2 +
          refinedSplineSample (42497 + j) * refinedSplineSample (42497 + j + 1))) =
      351677445963629701000820304616089 :=
  ((refined_cubic_energy_diff_eq 331 42497 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check331

private theorem through331 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (42113 + j) ^ 2 +
          refinedSplineSample (42113 + j) * refinedSplineSample (42113 + j + 1))) =
      1420983392399581018331057171677776 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through330]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row331]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check332 :
    refinedCubicEnergyDiff 332 42625 128 (refinedSplineSample 42753) =
      349158899412912924741241571102544 := by
  decide_cbv

private theorem row332 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (42625 + j) ^ 2 +
          refinedSplineSample (42625 + j) * refinedSplineSample (42625 + j + 1))) =
      349158899412912924741241571102544 :=
  ((refined_cubic_energy_diff_eq 332 42625 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check332

private theorem through332 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (42113 + j) ^ 2 +
          refinedSplineSample (42113 + j) * refinedSplineSample (42113 + j + 1))) =
      1770142291812493943072298742780320 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through331]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row332]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check333 :
    refinedCubicEnergyDiff 333 42753 128 (refinedSplineSample 42881) =
      346560567390746436098088543900930 := by
  decide_cbv

private theorem row333 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (42753 + j) ^ 2 +
          refinedSplineSample (42753 + j) * refinedSplineSample (42753 + j + 1))) =
      346560567390746436098088543900930 :=
  ((refined_cubic_energy_diff_eq 333 42753 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check333

private theorem through333 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (42113 + j) ^ 2 +
          refinedSplineSample (42113 + j) * refinedSplineSample (42113 + j + 1))) =
      2116702859203240379170387286681250 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through332]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row333]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check334 :
    refinedCubicEnergyDiff 334 42881 128 (refinedSplineSample 43009) =
      343885385139295376846441151074532 := by
  decide_cbv

private theorem row334 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (42881 + j) ^ 2 +
          refinedSplineSample (42881 + j) * refinedSplineSample (42881 + j + 1))) =
      343885385139295376846441151074532 :=
  ((refined_cubic_energy_diff_eq 334 42881 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check334

private theorem through334 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (42113 + j) ^ 2 +
          refinedSplineSample (42113 + j) * refinedSplineSample (42113 + j + 1))) =
      2460588244342535756016828437755782 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through333]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row334]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check335 :
    refinedCubicEnergyDiff 335 43009 128 (refinedSplineSample 43137) =
      341136478372336425258212820487835 := by
  decide_cbv

private theorem row335 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (43009 + j) ^ 2 +
          refinedSplineSample (43009 + j) * refinedSplineSample (43009 + j + 1))) =
      341136478372336425258212820487835 :=
  ((refined_cubic_energy_diff_eq 335 43009 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check335

private theorem through335 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (42113 + j) ^ 2 +
          refinedSplineSample (42113 + j) * refinedSplineSample (42113 + j + 1))) =
      2801724722714872181275041258243617 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through334]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row335]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_328 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (42113 + j) ^ 2 +
          refinedSplineSample (42113 + j) * refinedSplineSample (42113 + j + 1))) =
      2801724722714872181275041258243617 :=
  through335

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
