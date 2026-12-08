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
private theorem check184 :
    refinedCubicEnergyDiff 184 23681 128 (refinedSplineSample 23809) =
      12291533786850290002833679360053 := by
  decide_cbv

private theorem row184 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (23681 + j) ^ 2 +
          refinedSplineSample (23681 + j) * refinedSplineSample (23681 + j + 1))) =
      12291533786850290002833679360053 :=
  ((refined_cubic_energy_diff_eq 184 23681 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check184

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check185 :
    refinedCubicEnergyDiff 185 23809 128 (refinedSplineSample 23937) =
      13847065314783546843388871864336 := by
  decide_cbv

private theorem row185 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (23809 + j) ^ 2 +
          refinedSplineSample (23809 + j) * refinedSplineSample (23809 + j + 1))) =
      13847065314783546843388871864336 :=
  ((refined_cubic_energy_diff_eq 185 23809 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check185

private theorem through185 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (23681 + j) ^ 2 +
          refinedSplineSample (23681 + j) * refinedSplineSample (23681 + j + 1))) =
      26138599101633836846222551224389 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row184]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row185]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check186 :
    refinedCubicEnergyDiff 186 23937 128 (refinedSplineSample 24065) =
      15516353241749346968349427209389 := by
  decide_cbv

private theorem row186 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (23937 + j) ^ 2 +
          refinedSplineSample (23937 + j) * refinedSplineSample (23937 + j + 1))) =
      15516353241749346968349427209389 :=
  ((refined_cubic_energy_diff_eq 186 23937 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check186

private theorem through186 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (23681 + j) ^ 2 +
          refinedSplineSample (23681 + j) * refinedSplineSample (23681 + j + 1))) =
      41654952343383183814571978433778 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through185]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row186]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check187 :
    refinedCubicEnergyDiff 187 24065 128 (refinedSplineSample 24193) =
      17299428369455112271197381451392 := by
  decide_cbv

private theorem row187 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (24065 + j) ^ 2 +
          refinedSplineSample (24065 + j) * refinedSplineSample (24065 + j + 1))) =
      17299428369455112271197381451392 :=
  ((refined_cubic_energy_diff_eq 187 24065 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check187

private theorem through187 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (23681 + j) ^ 2 +
          refinedSplineSample (23681 + j) * refinedSplineSample (23681 + j + 1))) =
      58954380712838296085769359885170 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through186]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row187]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check188 :
    refinedCubicEnergyDiff 188 24193 128 (refinedSplineSample 24321) =
      19195674870859114240045943301056 := by
  decide_cbv

private theorem row188 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (24193 + j) ^ 2 +
          refinedSplineSample (24193 + j) * refinedSplineSample (24193 + j + 1))) =
      19195674870859114240045943301056 :=
  ((refined_cubic_energy_diff_eq 188 24193 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check188

private theorem through188 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (23681 + j) ^ 2 +
          refinedSplineSample (23681 + j) * refinedSplineSample (23681 + j + 1))) =
      78150055583697410325815303186226 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through187]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row188]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check189 :
    refinedCubicEnergyDiff 189 24321 128 (refinedSplineSample 24449) =
      21203831024159012105457713470837 := by
  decide_cbv

private theorem row189 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (24321 + j) ^ 2 +
          refinedSplineSample (24321 + j) * refinedSplineSample (24321 + j + 1))) =
      21203831024159012105457713470837 :=
  ((refined_cubic_energy_diff_eq 189 24321 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check189

private theorem through189 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (23681 + j) ^ 2 +
          refinedSplineSample (23681 + j) * refinedSplineSample (23681 + j + 1))) =
      99353886607856422431273016657063 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through188]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row189]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check190 :
    refinedCubicEnergyDiff 190 24449 128 (refinedSplineSample 24577) =
      23322020069915941966516725644384 := by
  decide_cbv

private theorem row190 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (24449 + j) ^ 2 +
          refinedSplineSample (24449 + j) * refinedSplineSample (24449 + j + 1))) =
      23322020069915941966516725644384 :=
  ((refined_cubic_energy_diff_eq 190 24449 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check190

private theorem through190 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (23681 + j) ^ 2 +
          refinedSplineSample (23681 + j) * refinedSplineSample (23681 + j + 1))) =
      122675906677772364397789742301447 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through189]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row190]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check191 :
    refinedCubicEnergyDiff 191 24577 128 (refinedSplineSample 24705) =
      25547840746763267088352614805159 := by
  decide_cbv

private theorem row191 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (24577 + j) ^ 2 +
          refinedSplineSample (24577 + j) * refinedSplineSample (24577 + j + 1))) =
      25547840746763267088352614805159 :=
  ((refined_cubic_energy_diff_eq 191 24577 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check191

private theorem through191 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (23681 + j) ^ 2 +
          refinedSplineSample (23681 + j) * refinedSplineSample (23681 + j + 1))) =
      148223747424535631486142357106606 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through190]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row191]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_184 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (23681 + j) ^ 2 +
          refinedSplineSample (23681 + j) * refinedSplineSample (23681 + j + 1))) =
      148223747424535631486142357106606 :=
  through191

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
