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
private theorem check152 :
    refinedCubicEnergyDiff 152 19585 128 (refinedSplineSample 19713) =
      58704424568293314775873325739 := by
  decide_cbv

private theorem row152 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (19585 + j) ^ 2 +
          refinedSplineSample (19585 + j) * refinedSplineSample (19585 + j + 1))) =
      58704424568293314775873325739 :=
  ((refined_cubic_energy_diff_eq 152 19585 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check152

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check153 :
    refinedCubicEnergyDiff 153 19713 128 (refinedSplineSample 19841) =
      53624037026178780814218948008 := by
  decide_cbv

private theorem row153 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (19713 + j) ^ 2 +
          refinedSplineSample (19713 + j) * refinedSplineSample (19713 + j + 1))) =
      53624037026178780814218948008 :=
  ((refined_cubic_energy_diff_eq 153 19713 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check153

private theorem through153 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (19585 + j) ^ 2 +
          refinedSplineSample (19585 + j) * refinedSplineSample (19585 + j + 1))) =
      112328461594472095590092273747 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row152]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row153]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check154 :
    refinedCubicEnergyDiff 154 19841 128 (refinedSplineSample 19969) =
      46410722074043730183611030788 := by
  decide_cbv

private theorem row154 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (19841 + j) ^ 2 +
          refinedSplineSample (19841 + j) * refinedSplineSample (19841 + j + 1))) =
      46410722074043730183611030788 :=
  ((refined_cubic_energy_diff_eq 154 19841 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check154

private theorem through154 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (19585 + j) ^ 2 +
          refinedSplineSample (19585 + j) * refinedSplineSample (19585 + j + 1))) =
      158739183668515825773703304535 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through153]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row154]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check155 :
    refinedCubicEnergyDiff 155 19969 128 (refinedSplineSample 20097) =
      37449586905552651338898121448 := by
  decide_cbv

private theorem row155 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (19969 + j) ^ 2 +
          refinedSplineSample (19969 + j) * refinedSplineSample (19969 + j + 1))) =
      37449586905552651338898121448 :=
  ((refined_cubic_energy_diff_eq 155 19969 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check155

private theorem through155 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (19585 + j) ^ 2 +
          refinedSplineSample (19585 + j) * refinedSplineSample (19585 + j + 1))) =
      196188770574068477112601425983 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through154]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row155]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check156 :
    refinedCubicEnergyDiff 156 20097 128 (refinedSplineSample 20225) =
      27393953271308543083409993798 := by
  decide_cbv

private theorem row156 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (20097 + j) ^ 2 +
          refinedSplineSample (20097 + j) * refinedSplineSample (20097 + j + 1))) =
      27393953271308543083409993798 :=
  ((refined_cubic_energy_diff_eq 156 20097 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check156

private theorem through156 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (19585 + j) ^ 2 +
          refinedSplineSample (19585 + j) * refinedSplineSample (19585 + j + 1))) =
      223582723845377020196011419781 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through155]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row156]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check157 :
    refinedCubicEnergyDiff 157 20225 128 (refinedSplineSample 20353) =
      17199454981837467658700740963 := by
  decide_cbv

private theorem row157 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (20225 + j) ^ 2 +
          refinedSplineSample (20225 + j) * refinedSplineSample (20225 + j + 1))) =
      17199454981837467658700740963 :=
  ((refined_cubic_energy_diff_eq 157 20225 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check157

private theorem through157 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (19585 + j) ^ 2 +
          refinedSplineSample (19585 + j) * refinedSplineSample (19585 + j + 1))) =
      240782178827214487854712160744 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through156]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row157]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check158 :
    refinedCubicEnergyDiff 158 20353 128 (refinedSplineSample 20481) =
      8155275931489447533745783605 := by
  decide_cbv

private theorem row158 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (20353 + j) ^ 2 +
          refinedSplineSample (20353 + j) * refinedSplineSample (20353 + j + 1))) =
      8155275931489447533745783605 :=
  ((refined_cubic_energy_diff_eq 158 20353 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check158

private theorem through158 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (19585 + j) ^ 2 +
          refinedSplineSample (19585 + j) * refinedSplineSample (19585 + j + 1))) =
      248937454758703935388457944349 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through157]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row158]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check159 :
    refinedCubicEnergyDiff 159 20481 128 (refinedSplineSample 20609) =
      1911486551534467744288289238 := by
  decide_cbv

private theorem row159 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (20481 + j) ^ 2 +
          refinedSplineSample (20481 + j) * refinedSplineSample (20481 + j + 1))) =
      1911486551534467744288289238 :=
  ((refined_cubic_energy_diff_eq 159 20481 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check159

private theorem through159 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (19585 + j) ^ 2 +
          refinedSplineSample (19585 + j) * refinedSplineSample (19585 + j + 1))) =
      250848941310238403132746233587 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through158]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row159]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_152 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (19585 + j) ^ 2 +
          refinedSplineSample (19585 + j) * refinedSplineSample (19585 + j + 1))) =
      250848941310238403132746233587 :=
  through159

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
