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
private theorem check160 :
    refinedCubicEnergyDiff 160 20609 128 (refinedSplineSample 20737) =
      500113208842096708716323319 := by
  decide_cbv

private theorem row160 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (20609 + j) ^ 2 +
          refinedSplineSample (20609 + j) * refinedSplineSample (20609 + j + 1))) =
      500113208842096708716323319 :=
  ((refined_cubic_energy_diff_eq 160 20609 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check160

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check161 :
    refinedCubicEnergyDiff 161 20737 128 (refinedSplineSample 20865) =
      6350463073443059876020664116 := by
  decide_cbv

private theorem row161 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (20737 + j) ^ 2 +
          refinedSplineSample (20737 + j) * refinedSplineSample (20737 + j + 1))) =
      6350463073443059876020664116 :=
  ((refined_cubic_energy_diff_eq 161 20737 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check161

private theorem through161 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (20609 + j) ^ 2 +
          refinedSplineSample (20609 + j) * refinedSplineSample (20609 + j + 1))) =
      6850576282285156584736987435 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row160]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row161]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check162 :
    refinedCubicEnergyDiff 162 20865 128 (refinedSplineSample 20993) =
      22294235791695695374320960435 := by
  decide_cbv

private theorem row162 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (20865 + j) ^ 2 +
          refinedSplineSample (20865 + j) * refinedSplineSample (20865 + j + 1))) =
      22294235791695695374320960435 :=
  ((refined_cubic_energy_diff_eq 162 20865 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check162

private theorem through162 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (20609 + j) ^ 2 +
          refinedSplineSample (20609 + j) * refinedSplineSample (20609 + j + 1))) =
      29144812073980851959057947870 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through161]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row162]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check163 :
    refinedCubicEnergyDiff 163 20993 128 (refinedSplineSample 21121) =
      51559567251166985349137394553 := by
  decide_cbv

private theorem row163 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (20993 + j) ^ 2 +
          refinedSplineSample (20993 + j) * refinedSplineSample (20993 + j + 1))) =
      51559567251166985349137394553 :=
  ((refined_cubic_energy_diff_eq 163 20993 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check163

private theorem through163 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (20609 + j) ^ 2 +
          refinedSplineSample (20609 + j) * refinedSplineSample (20609 + j + 1))) =
      80704379325147837308195342423 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through162]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row163]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check164 :
    refinedCubicEnergyDiff 164 21121 128 (refinedSplineSample 21249) =
      97767595266442961567217149033 := by
  decide_cbv

private theorem row164 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (21121 + j) ^ 2 +
          refinedSplineSample (21121 + j) * refinedSplineSample (21121 + j + 1))) =
      97767595266442961567217149033 :=
  ((refined_cubic_energy_diff_eq 164 21121 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check164

private theorem through164 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (20609 + j) ^ 2 +
          refinedSplineSample (20609 + j) * refinedSplineSample (20609 + j + 1))) =
      178471974591590798875412491456 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through163]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row164]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check165 :
    refinedCubicEnergyDiff 165 21249 128 (refinedSplineSample 21377) =
      164927657782344315470384693076 := by
  decide_cbv

private theorem row165 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (21249 + j) ^ 2 +
          refinedSplineSample (21249 + j) * refinedSplineSample (21249 + j + 1))) =
      164927657782344315470384693076 :=
  ((refined_cubic_energy_diff_eq 165 21249 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check165

private theorem through165 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (20609 + j) ^ 2 +
          refinedSplineSample (20609 + j) * refinedSplineSample (20609 + j + 1))) =
      343399632373935114345797184532 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through164]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row165]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check166 :
    refinedCubicEnergyDiff 166 21377 128 (refinedSplineSample 21505) =
      257409356737529327229769889015 := by
  decide_cbv

private theorem row166 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (21377 + j) ^ 2 +
          refinedSplineSample (21377 + j) * refinedSplineSample (21377 + j + 1))) =
      257409356737529327229769889015 :=
  ((refined_cubic_energy_diff_eq 166 21377 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check166

private theorem through166 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (20609 + j) ^ 2 +
          refinedSplineSample (20609 + j) * refinedSplineSample (20609 + j + 1))) =
      600808989111464441575567073547 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through165]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row166]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check167 :
    refinedCubicEnergyDiff 167 21505 128 (refinedSplineSample 21633) =
      379903373509088577999696001229 := by
  decide_cbv

private theorem row167 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (21505 + j) ^ 2 +
          refinedSplineSample (21505 + j) * refinedSplineSample (21505 + j + 1))) =
      379903373509088577999696001229 :=
  ((refined_cubic_energy_diff_eq 167 21505 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check167

private theorem through167 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (20609 + j) ^ 2 +
          refinedSplineSample (20609 + j) * refinedSplineSample (20609 + j + 1))) =
      980712362620553019575263074776 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through166]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row167]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_160 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (20609 + j) ^ 2 +
          refinedSplineSample (20609 + j) * refinedSplineSample (20609 + j + 1))) =
      980712362620553019575263074776 :=
  through167

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
