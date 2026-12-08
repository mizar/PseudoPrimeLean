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
private theorem check176 :
    refinedCubicEnergyDiff 176 22657 128 (refinedSplineSample 22785) =
      3721889103300743083940237008127 := by
  decide_cbv

private theorem row176 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (22657 + j) ^ 2 +
          refinedSplineSample (22657 + j) * refinedSplineSample (22657 + j + 1))) =
      3721889103300743083940237008127 :=
  ((refined_cubic_energy_diff_eq 176 22657 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check176

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check177 :
    refinedCubicEnergyDiff 177 22785 128 (refinedSplineSample 22913) =
      4446320579106913005491066037997 := by
  decide_cbv

private theorem row177 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (22785 + j) ^ 2 +
          refinedSplineSample (22785 + j) * refinedSplineSample (22785 + j + 1))) =
      4446320579106913005491066037997 :=
  ((refined_cubic_energy_diff_eq 177 22785 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check177

private theorem through177 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (22657 + j) ^ 2 +
          refinedSplineSample (22657 + j) * refinedSplineSample (22657 + j + 1))) =
      8168209682407656089431303046124 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row176]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row177]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check178 :
    refinedCubicEnergyDiff 178 22913 128 (refinedSplineSample 23041) =
      5261521062189208221269009056297 := by
  decide_cbv

private theorem row178 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (22913 + j) ^ 2 +
          refinedSplineSample (22913 + j) * refinedSplineSample (22913 + j + 1))) =
      5261521062189208221269009056297 :=
  ((refined_cubic_energy_diff_eq 178 22913 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check178

private theorem through178 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (22657 + j) ^ 2 +
          refinedSplineSample (22657 + j) * refinedSplineSample (22657 + j + 1))) =
      13429730744596864310700312102421 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through177]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row178]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check179 :
    refinedCubicEnergyDiff 179 23041 128 (refinedSplineSample 23169) =
      6172247445208422384032687496043 := by
  decide_cbv

private theorem row179 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (23041 + j) ^ 2 +
          refinedSplineSample (23041 + j) * refinedSplineSample (23041 + j + 1))) =
      6172247445208422384032687496043 :=
  ((refined_cubic_energy_diff_eq 179 23041 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check179

private theorem through179 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (22657 + j) ^ 2 +
          refinedSplineSample (22657 + j) * refinedSplineSample (22657 + j + 1))) =
      19601978189805286694732999598464 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through178]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row179]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check180 :
    refinedCubicEnergyDiff 180 23169 128 (refinedSplineSample 23297) =
      7182822103380330355863459967149 := by
  decide_cbv

private theorem row180 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (23169 + j) ^ 2 +
          refinedSplineSample (23169 + j) * refinedSplineSample (23169 + j + 1))) =
      7182822103380330355863459967149 :=
  ((refined_cubic_energy_diff_eq 180 23169 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check180

private theorem through180 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (22657 + j) ^ 2 +
          refinedSplineSample (22657 + j) * refinedSplineSample (22657 + j + 1))) =
      26784800293185617050596459565613 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through179]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row180]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check181 :
    refinedCubicEnergyDiff 181 23297 128 (refinedSplineSample 23425) =
      8297064715174594926655990734187 := by
  decide_cbv

private theorem row181 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (23297 + j) ^ 2 +
          refinedSplineSample (23297 + j) * refinedSplineSample (23297 + j + 1))) =
      8297064715174594926655990734187 :=
  ((refined_cubic_energy_diff_eq 181 23297 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check181

private theorem through181 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (22657 + j) ^ 2 +
          refinedSplineSample (22657 + j) * refinedSplineSample (22657 + j + 1))) =
      35081865008360211977252450299800 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through180]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row181]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check182 :
    refinedCubicEnergyDiff 182 23425 128 (refinedSplineSample 23553) =
      9518248060056966294864886844766 := by
  decide_cbv

private theorem row182 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (23425 + j) ^ 2 +
          refinedSplineSample (23425 + j) * refinedSplineSample (23425 + j + 1))) =
      9518248060056966294864886844766 :=
  ((refined_cubic_energy_diff_eq 182 23425 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check182

private theorem through182 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (22657 + j) ^ 2 +
          refinedSplineSample (22657 + j) * refinedSplineSample (22657 + j + 1))) =
      44600113068417178272117337144566 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through181]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row182]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check183 :
    refinedCubicEnergyDiff 183 23553 128 (refinedSplineSample 23681) =
      10849055524503212333024663487280 := by
  decide_cbv

private theorem row183 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (23553 + j) ^ 2 +
          refinedSplineSample (23553 + j) * refinedSplineSample (23553 + j + 1))) =
      10849055524503212333024663487280 :=
  ((refined_cubic_energy_diff_eq 183 23553 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check183

private theorem through183 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (22657 + j) ^ 2 +
          refinedSplineSample (22657 + j) * refinedSplineSample (22657 + j + 1))) =
      55449168592920390605142000631846 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through182]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row183]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_176 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (22657 + j) ^ 2 +
          refinedSplineSample (22657 + j) * refinedSplineSample (22657 + j + 1))) =
      55449168592920390605142000631846 :=
  through183

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
