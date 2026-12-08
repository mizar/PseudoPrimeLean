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
private theorem check104 :
    refinedCubicEnergyDiff 104 13441 128 (refinedSplineSample 13569) = 95627305840006738564837 := by
  decide_cbv

private theorem row104 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (13441 + j) ^ 2 +
          refinedSplineSample (13441 + j) * refinedSplineSample (13441 + j + 1))) =
      95627305840006738564837 :=
  ((refined_cubic_energy_diff_eq 104 13441 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check104

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check105 :
    refinedCubicEnergyDiff 105 13569 128 (refinedSplineSample 13697) =
      742530541880167283907514 := by
  decide_cbv

private theorem row105 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (13569 + j) ^ 2 +
          refinedSplineSample (13569 + j) * refinedSplineSample (13569 + j + 1))) =
      742530541880167283907514 :=
  ((refined_cubic_energy_diff_eq 105 13569 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check105

private theorem through105 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (13441 + j) ^ 2 +
          refinedSplineSample (13441 + j) * refinedSplineSample (13441 + j + 1))) =
      838157847720174022472351 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row104]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row105]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check106 :
    refinedCubicEnergyDiff 106 13697 128 (refinedSplineSample 13825) =
      2984977466233325841537919 := by
  decide_cbv

private theorem row106 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (13697 + j) ^ 2 +
          refinedSplineSample (13697 + j) * refinedSplineSample (13697 + j + 1))) =
      2984977466233325841537919 :=
  ((refined_cubic_energy_diff_eq 106 13697 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check106

private theorem through106 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (13441 + j) ^ 2 +
          refinedSplineSample (13441 + j) * refinedSplineSample (13441 + j + 1))) =
      3823135313953499864010270 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through105]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row106]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check107 :
    refinedCubicEnergyDiff 107 13825 128 (refinedSplineSample 13953) =
      6042458738693997760056458 := by
  decide_cbv

private theorem row107 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (13825 + j) ^ 2 +
          refinedSplineSample (13825 + j) * refinedSplineSample (13825 + j + 1))) =
      6042458738693997760056458 :=
  ((refined_cubic_energy_diff_eq 107 13825 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check107

private theorem through107 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (13441 + j) ^ 2 +
          refinedSplineSample (13441 + j) * refinedSplineSample (13441 + j + 1))) =
      9865594052647497624066728 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through106]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row107]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check108 :
    refinedCubicEnergyDiff 108 13953 128 (refinedSplineSample 14081) =
      8641633512960174623420363 := by
  decide_cbv

private theorem row108 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (13953 + j) ^ 2 +
          refinedSplineSample (13953 + j) * refinedSplineSample (13953 + j + 1))) =
      8641633512960174623420363 :=
  ((refined_cubic_energy_diff_eq 108 13953 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check108

private theorem through108 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (13441 + j) ^ 2 +
          refinedSplineSample (13441 + j) * refinedSplineSample (13441 + j + 1))) =
      18507227565607672247487091 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through107]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row108]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check109 :
    refinedCubicEnergyDiff 109 14081 128 (refinedSplineSample 14209) =
      9418547441755570955108162 := by
  decide_cbv

private theorem row109 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (14081 + j) ^ 2 +
          refinedSplineSample (14081 + j) * refinedSplineSample (14081 + j + 1))) =
      9418547441755570955108162 :=
  ((refined_cubic_energy_diff_eq 109 14081 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check109

private theorem through109 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (13441 + j) ^ 2 +
          refinedSplineSample (13441 + j) * refinedSplineSample (13441 + j + 1))) =
      27925775007363243202595253 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through108]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row109]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check110 :
    refinedCubicEnergyDiff 110 14209 128 (refinedSplineSample 14337) =
      7588652049784774079142950 := by
  decide_cbv

private theorem row110 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (14209 + j) ^ 2 +
          refinedSplineSample (14209 + j) * refinedSplineSample (14209 + j + 1))) =
      7588652049784774079142950 :=
  ((refined_cubic_energy_diff_eq 110 14209 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check110

private theorem through110 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (13441 + j) ^ 2 +
          refinedSplineSample (13441 + j) * refinedSplineSample (13441 + j + 1))) =
      35514427057148017281738203 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through109]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row110]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check111 :
    refinedCubicEnergyDiff 111 14337 128 (refinedSplineSample 14465) =
      3716801460693001918170211 := by
  decide_cbv

private theorem row111 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (14337 + j) ^ 2 +
          refinedSplineSample (14337 + j) * refinedSplineSample (14337 + j + 1))) =
      3716801460693001918170211 :=
  ((refined_cubic_energy_diff_eq 111 14337 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check111

private theorem through111 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (13441 + j) ^ 2 +
          refinedSplineSample (13441 + j) * refinedSplineSample (13441 + j + 1))) =
      39231228517841019199908414 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through110]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row111]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_104 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (13441 + j) ^ 2 +
          refinedSplineSample (13441 + j) * refinedSplineSample (13441 + j + 1))) =
      39231228517841019199908414 :=
  through111

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
