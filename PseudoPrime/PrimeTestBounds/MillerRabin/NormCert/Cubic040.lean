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
private theorem check40 :
    refinedCubicEnergyDiff 40 5249 128 (refinedSplineSample 5377) = 5697148338701444800150 := by
  decide_cbv

private theorem row40 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (5249 + j) ^ 2 +
          refinedSplineSample (5249 + j) * refinedSplineSample (5249 + j + 1))) =
      5697148338701444800150 :=
  ((refined_cubic_energy_diff_eq 40 5249 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check40

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check41 :
    refinedCubicEnergyDiff 41 5377 128 (refinedSplineSample 5505) = 4788625661106272347897 := by
  decide_cbv

private theorem row41 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (5377 + j) ^ 2 +
          refinedSplineSample (5377 + j) * refinedSplineSample (5377 + j + 1))) =
      4788625661106272347897 :=
  ((refined_cubic_energy_diff_eq 41 5377 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check41

private theorem through41 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (5249 + j) ^ 2 +
          refinedSplineSample (5249 + j) * refinedSplineSample (5249 + j + 1))) =
      10485773999807717148047 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row40]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row41]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check42 :
    refinedCubicEnergyDiff 42 5505 128 (refinedSplineSample 5633) = 3036613034646679930395 := by
  decide_cbv

private theorem row42 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (5505 + j) ^ 2 +
          refinedSplineSample (5505 + j) * refinedSplineSample (5505 + j + 1))) =
      3036613034646679930395 :=
  ((refined_cubic_energy_diff_eq 42 5505 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check42

private theorem through42 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (5249 + j) ^ 2 +
          refinedSplineSample (5249 + j) * refinedSplineSample (5249 + j + 1))) =
      13522387034454397078442 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through41]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row42]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check43 :
    refinedCubicEnergyDiff 43 5633 128 (refinedSplineSample 5761) = 1262282538570020876071 := by
  decide_cbv

private theorem row43 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (5633 + j) ^ 2 +
          refinedSplineSample (5633 + j) * refinedSplineSample (5633 + j + 1))) =
      1262282538570020876071 :=
  ((refined_cubic_energy_diff_eq 43 5633 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check43

private theorem through43 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (5249 + j) ^ 2 +
          refinedSplineSample (5249 + j) * refinedSplineSample (5249 + j + 1))) =
      14784669573024417954513 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through42]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row43]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check44 :
    refinedCubicEnergyDiff 44 5761 128 (refinedSplineSample 5889) = 191222313595248099635 := by
  decide_cbv

private theorem row44 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (5761 + j) ^ 2 +
          refinedSplineSample (5761 + j) * refinedSplineSample (5761 + j + 1))) =
      191222313595248099635 :=
  ((refined_cubic_energy_diff_eq 44 5761 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check44

private theorem through44 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (5249 + j) ^ 2 +
          refinedSplineSample (5249 + j) * refinedSplineSample (5249 + j + 1))) =
      14975891886619666054148 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through43]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row44]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check45 :
    refinedCubicEnergyDiff 45 5889 128 (refinedSplineSample 6017) = 158602897216173887972 := by
  decide_cbv

private theorem row45 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (5889 + j) ^ 2 +
          refinedSplineSample (5889 + j) * refinedSplineSample (5889 + j + 1))) =
      158602897216173887972 :=
  ((refined_cubic_energy_diff_eq 45 5889 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check45

private theorem through45 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (5249 + j) ^ 2 +
          refinedSplineSample (5249 + j) * refinedSplineSample (5249 + j + 1))) =
      15134494783835839942120 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through44]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row45]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check46 :
    refinedCubicEnergyDiff 46 6017 128 (refinedSplineSample 6145) = 986891727844665462077 := by
  decide_cbv

private theorem row46 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (6017 + j) ^ 2 +
          refinedSplineSample (6017 + j) * refinedSplineSample (6017 + j + 1))) =
      986891727844665462077 :=
  ((refined_cubic_energy_diff_eq 46 6017 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check46

private theorem through46 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (5249 + j) ^ 2 +
          refinedSplineSample (5249 + j) * refinedSplineSample (5249 + j + 1))) =
      16121386511680505404197 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through45]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row46]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check47 :
    refinedCubicEnergyDiff 47 6145 128 (refinedSplineSample 6273) = 2116701520095633463973 := by
  decide_cbv

private theorem row47 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (6145 + j) ^ 2 +
          refinedSplineSample (6145 + j) * refinedSplineSample (6145 + j + 1))) =
      2116701520095633463973 :=
  ((refined_cubic_energy_diff_eq 47 6145 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check47

private theorem through47 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (5249 + j) ^ 2 +
          refinedSplineSample (5249 + j) * refinedSplineSample (5249 + j + 1))) =
      18238088031776138868170 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through46]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row47]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_40 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (5249 + j) ^ 2 +
          refinedSplineSample (5249 + j) * refinedSplineSample (5249 + j + 1))) =
      18238088031776138868170 :=
  through47

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
