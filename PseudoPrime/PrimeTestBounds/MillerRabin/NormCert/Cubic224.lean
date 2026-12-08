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
private theorem check224 :
    refinedCubicEnergyDiff 224 28801 128 (refinedSplineSample 28929) =
      138353018404442262479822155275161 := by
  decide_cbv

private theorem row224 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (28801 + j) ^ 2 +
          refinedSplineSample (28801 + j) * refinedSplineSample (28801 + j + 1))) =
      138353018404442262479822155275161 :=
  ((refined_cubic_energy_diff_eq 224 28801 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check224

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check225 :
    refinedCubicEnergyDiff 225 28929 128 (refinedSplineSample 29057) =
      142533043281292819241091571660220 := by
  decide_cbv

private theorem row225 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (28929 + j) ^ 2 +
          refinedSplineSample (28929 + j) * refinedSplineSample (28929 + j + 1))) =
      142533043281292819241091571660220 :=
  ((refined_cubic_energy_diff_eq 225 28929 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check225

private theorem through225 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (28801 + j) ^ 2 +
          refinedSplineSample (28801 + j) * refinedSplineSample (28801 + j + 1))) =
      280886061685735081720913726935381 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row224]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row225]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check226 :
    refinedCubicEnergyDiff 226 29057 128 (refinedSplineSample 29185) =
      146741909140640665677883233913990 := by
  decide_cbv

private theorem row226 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (29057 + j) ^ 2 +
          refinedSplineSample (29057 + j) * refinedSplineSample (29057 + j + 1))) =
      146741909140640665677883233913990 :=
  ((refined_cubic_energy_diff_eq 226 29057 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check226

private theorem through226 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (28801 + j) ^ 2 +
          refinedSplineSample (28801 + j) * refinedSplineSample (28801 + j + 1))) =
      427627970826375747398796960849371 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through225]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row226]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check227 :
    refinedCubicEnergyDiff 227 29185 128 (refinedSplineSample 29313) =
      150977767118082820866965034117656 := by
  decide_cbv

private theorem row227 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (29185 + j) ^ 2 +
          refinedSplineSample (29185 + j) * refinedSplineSample (29185 + j + 1))) =
      150977767118082820866965034117656 :=
  ((refined_cubic_energy_diff_eq 227 29185 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check227

private theorem through227 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (28801 + j) ^ 2 +
          refinedSplineSample (28801 + j) * refinedSplineSample (28801 + j + 1))) =
      578605737944458568265761994967027 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through226]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row227]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check228 :
    refinedCubicEnergyDiff 228 29313 128 (refinedSplineSample 29441) =
      155238595924150954052593304141920 := by
  decide_cbv

private theorem row228 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (29313 + j) ^ 2 +
          refinedSplineSample (29313 + j) * refinedSplineSample (29313 + j + 1))) =
      155238595924150954052593304141920 :=
  ((refined_cubic_energy_diff_eq 228 29313 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check228

private theorem through228 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (28801 + j) ^ 2 +
          refinedSplineSample (28801 + j) * refinedSplineSample (28801 + j + 1))) =
      733844333868609522318355299108947 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through227]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row228]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check229 :
    refinedCubicEnergyDiff 229 29441 128 (refinedSplineSample 29569) =
      159522275853583474664746259291695 := by
  decide_cbv

private theorem row229 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (29441 + j) ^ 2 +
          refinedSplineSample (29441 + j) * refinedSplineSample (29441 + j + 1))) =
      159522275853583474664746259291695 :=
  ((refined_cubic_energy_diff_eq 229 29441 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check229

private theorem through229 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (28801 + j) ^ 2 +
          refinedSplineSample (28801 + j) * refinedSplineSample (28801 + j + 1))) =
      893366609722192996983101558400642 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through228]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row229]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check230 :
    refinedCubicEnergyDiff 230 29569 128 (refinedSplineSample 29697) =
      163826564400207370922841845684111 := by
  decide_cbv

private theorem row230 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (29569 + j) ^ 2 +
          refinedSplineSample (29569 + j) * refinedSplineSample (29569 + j + 1))) =
      163826564400207370922841845684111 :=
  ((refined_cubic_energy_diff_eq 230 29569 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check230

private theorem through230 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (28801 + j) ^ 2 +
          refinedSplineSample (28801 + j) * refinedSplineSample (28801 + j + 1))) =
      1057193174122400367905943404084753 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through229]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row230]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check231 :
    refinedCubicEnergyDiff 231 29697 128 (refinedSplineSample 29825) =
      168149006678087771310133708188235 := by
  decide_cbv

private theorem row231 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (29697 + j) ^ 2 +
          refinedSplineSample (29697 + j) * refinedSplineSample (29697 + j + 1))) =
      168149006678087771310133708188235 :=
  ((refined_cubic_energy_diff_eq 231 29697 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check231

private theorem through231 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (28801 + j) ^ 2 +
          refinedSplineSample (28801 + j) * refinedSplineSample (28801 + j + 1))) =
      1225342180800488139216077112272988 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through230]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row231]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_224 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (28801 + j) ^ 2 +
          refinedSplineSample (28801 + j) * refinedSplineSample (28801 + j + 1))) =
      1225342180800488139216077112272988 :=
  through231

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
