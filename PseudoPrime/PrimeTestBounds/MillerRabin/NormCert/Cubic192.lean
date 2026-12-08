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
private theorem check192 :
    refinedCubicEnergyDiff 192 24705 128 (refinedSplineSample 24833) =
      27878450207343361930827914021767 := by
  decide_cbv

private theorem row192 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (24705 + j) ^ 2 +
          refinedSplineSample (24705 + j) * refinedSplineSample (24705 + j + 1))) =
      27878450207343361930827914021767 :=
  ((refined_cubic_energy_diff_eq 192 24705 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check192

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check193 :
    refinedCubicEnergyDiff 193 24833 128 (refinedSplineSample 24961) =
      30310607837508180823509353520637 := by
  decide_cbv

private theorem row193 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (24833 + j) ^ 2 +
          refinedSplineSample (24833 + j) * refinedSplineSample (24833 + j + 1))) =
      30310607837508180823509353520637 :=
  ((refined_cubic_energy_diff_eq 193 24833 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check193

private theorem through193 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (24705 + j) ^ 2 +
          refinedSplineSample (24705 + j) * refinedSplineSample (24705 + j + 1))) =
      58189058044851542754337267542404 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row192]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row193]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check194 :
    refinedCubicEnergyDiff 194 24961 128 (refinedSplineSample 25089) =
      32840717965656771992161006826030 := by
  decide_cbv

private theorem row194 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (24961 + j) ^ 2 +
          refinedSplineSample (24961 + j) * refinedSplineSample (24961 + j + 1))) =
      32840717965656771992161006826030 :=
  ((refined_cubic_energy_diff_eq 194 24961 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check194

private theorem through194 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (24705 + j) ^ 2 +
          refinedSplineSample (24705 + j) * refinedSplineSample (24705 + j + 1))) =
      91029776010508314746498274368434 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through193]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row194]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check195 :
    refinedCubicEnergyDiff 195 25089 128 (refinedSplineSample 25217) =
      35464947517386610347388915653487 := by
  decide_cbv

private theorem row195 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (25089 + j) ^ 2 +
          refinedSplineSample (25089 + j) * refinedSplineSample (25089 + j + 1))) =
      35464947517386610347388915653487 :=
  ((refined_cubic_energy_diff_eq 195 25089 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check195

private theorem through195 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (24705 + j) ^ 2 +
          refinedSplineSample (24705 + j) * refinedSplineSample (24705 + j + 1))) =
      126494723527894925093887190021921 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through194]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row195]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check196 :
    refinedCubicEnergyDiff 196 25217 128 (refinedSplineSample 25345) =
      38179359850733486242231096367760 := by
  decide_cbv

private theorem row196 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (25217 + j) ^ 2 +
          refinedSplineSample (25217 + j) * refinedSplineSample (25217 + j + 1))) =
      38179359850733486242231096367760 :=
  ((refined_cubic_energy_diff_eq 196 25217 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check196

private theorem through196 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (24705 + j) ^ 2 +
          refinedSplineSample (24705 + j) * refinedSplineSample (24705 + j + 1))) =
      164674083378628411336118286389681 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through195]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row196]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check197 :
    refinedCubicEnergyDiff 197 25345 128 (refinedSplineSample 25473) =
      40979963321183067902540386810690 := by
  decide_cbv

private theorem row197 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (25345 + j) ^ 2 +
          refinedSplineSample (25345 + j) * refinedSplineSample (25345 + j + 1))) =
      40979963321183067902540386810690 :=
  ((refined_cubic_energy_diff_eq 197 25345 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check197

private theorem through197 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (24705 + j) ^ 2 +
          refinedSplineSample (24705 + j) * refinedSplineSample (24705 + j + 1))) =
      205654046699811479238658673200371 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through196]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row197]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check198 :
    refinedCubicEnergyDiff 198 25473 128 (refinedSplineSample 25601) =
      43862764999646247601968297945433 := by
  decide_cbv

private theorem row198 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (25473 + j) ^ 2 +
          refinedSplineSample (25473 + j) * refinedSplineSample (25473 + j + 1))) =
      43862764999646247601968297945433 :=
  ((refined_cubic_energy_diff_eq 198 25473 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check198

private theorem through198 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (24705 + j) ^ 2 +
          refinedSplineSample (24705 + j) * refinedSplineSample (24705 + j + 1))) =
      249516811699457726840626971145804 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through197]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row198]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check199 :
    refinedCubicEnergyDiff 199 25601 128 (refinedSplineSample 25729) =
      46823809995332833421577245480736 := by
  decide_cbv

private theorem row199 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (25601 + j) ^ 2 +
          refinedSplineSample (25601 + j) * refinedSplineSample (25601 + j + 1))) =
      46823809995332833421577245480736 :=
  ((refined_cubic_energy_diff_eq 199 25601 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check199

private theorem through199 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (24705 + j) ^ 2 +
          refinedSplineSample (24705 + j) * refinedSplineSample (24705 + j + 1))) =
      296340621694790560262204216626540 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through198]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row199]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_192 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (24705 + j) ^ 2 +
          refinedSplineSample (24705 + j) * refinedSplineSample (24705 + j + 1))) =
      296340621694790560262204216626540 :=
  through199

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
