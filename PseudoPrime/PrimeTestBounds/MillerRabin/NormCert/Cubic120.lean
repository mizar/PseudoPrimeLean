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
private theorem check120 :
    refinedCubicEnergyDiff 120 15489 128 (refinedSplineSample 15617) =
      978744530691025441992900564 := by
  decide_cbv

private theorem row120 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (15489 + j) ^ 2 +
          refinedSplineSample (15489 + j) * refinedSplineSample (15489 + j + 1))) =
      978744530691025441992900564 :=
  ((refined_cubic_energy_diff_eq 120 15489 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check120

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check121 :
    refinedCubicEnergyDiff 121 15617 128 (refinedSplineSample 15745) =
      1321824129795623657388457888 := by
  decide_cbv

private theorem row121 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (15617 + j) ^ 2 +
          refinedSplineSample (15617 + j) * refinedSplineSample (15617 + j + 1))) =
      1321824129795623657388457888 :=
  ((refined_cubic_energy_diff_eq 121 15617 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check121

private theorem through121 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (15489 + j) ^ 2 +
          refinedSplineSample (15489 + j) * refinedSplineSample (15489 + j + 1))) =
      2300568660486649099381358452 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row120]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row121]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check122 :
    refinedCubicEnergyDiff 122 15745 128 (refinedSplineSample 15873) =
      1689815015663674911215405121 := by
  decide_cbv

private theorem row122 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (15745 + j) ^ 2 +
          refinedSplineSample (15745 + j) * refinedSplineSample (15745 + j + 1))) =
      1689815015663674911215405121 :=
  ((refined_cubic_energy_diff_eq 122 15745 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check122

private theorem through122 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (15489 + j) ^ 2 +
          refinedSplineSample (15489 + j) * refinedSplineSample (15489 + j + 1))) =
      3990383676150324010596763573 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through121]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row122]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check123 :
    refinedCubicEnergyDiff 123 15873 128 (refinedSplineSample 16001) =
      2053218928651762285076415423 := by
  decide_cbv

private theorem row123 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (15873 + j) ^ 2 +
          refinedSplineSample (15873 + j) * refinedSplineSample (15873 + j + 1))) =
      2053218928651762285076415423 :=
  ((refined_cubic_energy_diff_eq 123 15873 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check123

private theorem through123 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (15489 + j) ^ 2 +
          refinedSplineSample (15489 + j) * refinedSplineSample (15489 + j + 1))) =
      6043602604802086295673178996 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through122]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row123]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check124 :
    refinedCubicEnergyDiff 124 16001 128 (refinedSplineSample 16129) =
      2375919409216755394976779478 := by
  decide_cbv

private theorem row124 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (16001 + j) ^ 2 +
          refinedSplineSample (16001 + j) * refinedSplineSample (16001 + j + 1))) =
      2375919409216755394976779478 :=
  ((refined_cubic_energy_diff_eq 124 16001 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check124

private theorem through124 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (15489 + j) ^ 2 +
          refinedSplineSample (15489 + j) * refinedSplineSample (15489 + j + 1))) =
      8419522014018841690649958474 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through123]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row124]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check125 :
    refinedCubicEnergyDiff 125 16129 128 (refinedSplineSample 16257) =
      2618950745887550872422597306 := by
  decide_cbv

private theorem row125 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (16129 + j) ^ 2 +
          refinedSplineSample (16129 + j) * refinedSplineSample (16129 + j + 1))) =
      2618950745887550872422597306 :=
  ((refined_cubic_energy_diff_eq 125 16129 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check125

private theorem through125 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (15489 + j) ^ 2 +
          refinedSplineSample (15489 + j) * refinedSplineSample (15489 + j + 1))) =
      11038472759906392563072555780 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through124]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row125]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check126 :
    refinedCubicEnergyDiff 126 16257 128 (refinedSplineSample 16385) =
      2745263874624919222339861608 := by
  decide_cbv

private theorem row126 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (16257 + j) ^ 2 +
          refinedSplineSample (16257 + j) * refinedSplineSample (16257 + j + 1))) =
      2745263874624919222339861608 :=
  ((refined_cubic_energy_diff_eq 126 16257 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check126

private theorem through126 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (15489 + j) ^ 2 +
          refinedSplineSample (15489 + j) * refinedSplineSample (15489 + j + 1))) =
      13783736634531311785412417388 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through125]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row126]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check127 :
    refinedCubicEnergyDiff 127 16385 128 (refinedSplineSample 16513) =
      2725115727962750918211685871 := by
  decide_cbv

private theorem row127 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (16385 + j) ^ 2 +
          refinedSplineSample (16385 + j) * refinedSplineSample (16385 + j + 1))) =
      2725115727962750918211685871 :=
  ((refined_cubic_energy_diff_eq 127 16385 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check127

private theorem through127 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (15489 + j) ^ 2 +
          refinedSplineSample (15489 + j) * refinedSplineSample (15489 + j + 1))) =
      16508852362494062703624103259 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through126]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row127]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_120 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (15489 + j) ^ 2 +
          refinedSplineSample (15489 + j) * refinedSplineSample (15489 + j + 1))) =
      16508852362494062703624103259 :=
  through127

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
