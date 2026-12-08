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
private theorem check200 :
    refinedCubicEnergyDiff 200 25729 128 (refinedSplineSample 25857) =
      49859083620318870864538375534422 := by
  decide_cbv

private theorem row200 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (25729 + j) ^ 2 +
          refinedSplineSample (25729 + j) * refinedSplineSample (25729 + j + 1))) =
      49859083620318870864538375534422 :=
  ((refined_cubic_energy_diff_eq 200 25729 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check200

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check201 :
    refinedCubicEnergyDiff 201 25857 128 (refinedSplineSample 25985) =
      52964700966012846732480352494734 := by
  decide_cbv

private theorem row201 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (25857 + j) ^ 2 +
          refinedSplineSample (25857 + j) * refinedSplineSample (25857 + j + 1))) =
      52964700966012846732480352494734 :=
  ((refined_cubic_energy_diff_eq 201 25857 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check201

private theorem through201 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (25729 + j) ^ 2 +
          refinedSplineSample (25729 + j) * refinedSplineSample (25729 + j + 1))) =
      102823784586331717597018728029156 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row200]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row201]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check202 :
    refinedCubicEnergyDiff 202 25985 128 (refinedSplineSample 26113) =
      56137197833207701221770374104109 := by
  decide_cbv

private theorem row202 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (25985 + j) ^ 2 +
          refinedSplineSample (25985 + j) * refinedSplineSample (25985 + j + 1))) =
      56137197833207701221770374104109 :=
  ((refined_cubic_energy_diff_eq 202 25985 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check202

private theorem through202 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (25729 + j) ^ 2 +
          refinedSplineSample (25729 + j) * refinedSplineSample (25729 + j + 1))) =
      158960982419539418818789102133265 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through201]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row202]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check203 :
    refinedCubicEnergyDiff 203 26113 128 (refinedSplineSample 26241) =
      59373338113304286410903847810062 := by
  decide_cbv

private theorem row203 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (26113 + j) ^ 2 +
          refinedSplineSample (26113 + j) * refinedSplineSample (26113 + j + 1))) =
      59373338113304286410903847810062 :=
  ((refined_cubic_energy_diff_eq 203 26113 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check203

private theorem through203 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (25729 + j) ^ 2 +
          refinedSplineSample (25729 + j) * refinedSplineSample (25729 + j + 1))) =
      218334320532843705229692949943327 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through202]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row203]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check204 :
    refinedCubicEnergyDiff 204 26241 128 (refinedSplineSample 26369) =
      62669892546174190613969976045715 := by
  decide_cbv

private theorem row204 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (26241 + j) ^ 2 +
          refinedSplineSample (26241 + j) * refinedSplineSample (26241 + j + 1))) =
      62669892546174190613969976045715 :=
  ((refined_cubic_energy_diff_eq 204 26241 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check204

private theorem through204 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (25729 + j) ^ 2 +
          refinedSplineSample (25729 + j) * refinedSplineSample (25729 + j + 1))) =
      281004213079017895843662925989042 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through203]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row204]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check205 :
    refinedCubicEnergyDiff 205 26369 128 (refinedSplineSample 26497) =
      66023820370048453986309808429814 := by
  decide_cbv

private theorem row205 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (26369 + j) ^ 2 +
          refinedSplineSample (26369 + j) * refinedSplineSample (26369 + j + 1))) =
      66023820370048453986309808429814 :=
  ((refined_cubic_energy_diff_eq 205 26369 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check205

private theorem through205 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (25729 + j) ^ 2 +
          refinedSplineSample (25729 + j) * refinedSplineSample (25729 + j + 1))) =
      347028033449066349829972734418856 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through204]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row205]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check206 :
    refinedCubicEnergyDiff 206 26497 128 (refinedSplineSample 26625) =
      69432371475889111699218568085253 := by
  decide_cbv

private theorem row206 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (26497 + j) ^ 2 +
          refinedSplineSample (26497 + j) * refinedSplineSample (26497 + j + 1))) =
      69432371475889111699218568085253 :=
  ((refined_cubic_energy_diff_eq 206 26497 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check206

private theorem through206 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (25729 + j) ^ 2 +
          refinedSplineSample (25729 + j) * refinedSplineSample (25729 + j + 1))) =
      416460404924955461529191302504109 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through205]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row206]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check207 :
    refinedCubicEnergyDiff 207 26625 128 (refinedSplineSample 26753) =
      72893155790240349375954079157896 := by
  decide_cbv

private theorem row207 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (26625 + j) ^ 2 +
          refinedSplineSample (26625 + j) * refinedSplineSample (26625 + j + 1))) =
      72893155790240349375954079157896 :=
  ((refined_cubic_energy_diff_eq 207 26625 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check207

private theorem through207 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (25729 + j) ^ 2 +
          refinedSplineSample (25729 + j) * refinedSplineSample (25729 + j + 1))) =
      489353560715195810905145381662005 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through206]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row207]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_200 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (25729 + j) ^ 2 +
          refinedSplineSample (25729 + j) * refinedSplineSample (25729 + j + 1))) =
      489353560715195810905145381662005 :=
  through207

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
