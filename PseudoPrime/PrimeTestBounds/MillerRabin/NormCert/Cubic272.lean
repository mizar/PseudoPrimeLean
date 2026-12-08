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
private theorem check272 :
    refinedCubicEnergyDiff 272 34945 128 (refinedSplineSample 35073) =
      330888141995256845680011524252706 := by
  decide_cbv

private theorem row272 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (34945 + j) ^ 2 +
          refinedSplineSample (34945 + j) * refinedSplineSample (34945 + j + 1))) =
      330888141995256845680011524252706 :=
  ((refined_cubic_energy_diff_eq 272 34945 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check272

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check273 :
    refinedCubicEnergyDiff 273 35073 128 (refinedSplineSample 35201) =
      333867967911623929871152897906024 := by
  decide_cbv

private theorem row273 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (35073 + j) ^ 2 +
          refinedSplineSample (35073 + j) * refinedSplineSample (35073 + j + 1))) =
      333867967911623929871152897906024 :=
  ((refined_cubic_energy_diff_eq 273 35073 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check273

private theorem through273 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (34945 + j) ^ 2 +
          refinedSplineSample (34945 + j) * refinedSplineSample (34945 + j + 1))) =
      664756109906880775551164422158730 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row272]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row273]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check274 :
    refinedCubicEnergyDiff 274 35201 128 (refinedSplineSample 35329) =
      336774401040536326214842494197794 := by
  decide_cbv

private theorem row274 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (35201 + j) ^ 2 +
          refinedSplineSample (35201 + j) * refinedSplineSample (35201 + j + 1))) =
      336774401040536326214842494197794 :=
  ((refined_cubic_energy_diff_eq 274 35201 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check274

private theorem through274 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (34945 + j) ^ 2 +
          refinedSplineSample (34945 + j) * refinedSplineSample (34945 + j + 1))) =
      1001530510947417101766006916356524 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through273]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row274]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check275 :
    refinedCubicEnergyDiff 275 35329 128 (refinedSplineSample 35457) =
      339605915155476023000041052148559 := by
  decide_cbv

private theorem row275 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (35329 + j) ^ 2 +
          refinedSplineSample (35329 + j) * refinedSplineSample (35329 + j + 1))) =
      339605915155476023000041052148559 :=
  ((refined_cubic_energy_diff_eq 275 35329 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check275

private theorem through275 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (34945 + j) ^ 2 +
          refinedSplineSample (34945 + j) * refinedSplineSample (34945 + j + 1))) =
      1341136426102893124766047968505083 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through274]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row275]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check276 :
    refinedCubicEnergyDiff 276 35457 128 (refinedSplineSample 35585) =
      342361021109854537223238174658309 := by
  decide_cbv

private theorem row276 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (35457 + j) ^ 2 +
          refinedSplineSample (35457 + j) * refinedSplineSample (35457 + j + 1))) =
      342361021109854537223238174658309 :=
  ((refined_cubic_energy_diff_eq 276 35457 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check276

private theorem through276 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (34945 + j) ^ 2 +
          refinedSplineSample (34945 + j) * refinedSplineSample (34945 + j + 1))) =
      1683497447212747661989286143163392 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through275]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row276]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check277 :
    refinedCubicEnergyDiff 277 35585 128 (refinedSplineSample 35713) =
      345038206969207534103274216667959 := by
  decide_cbv

private theorem row277 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (35585 + j) ^ 2 +
          refinedSplineSample (35585 + j) * refinedSplineSample (35585 + j + 1))) =
      345038206969207534103274216667959 :=
  ((refined_cubic_energy_diff_eq 277 35585 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check277

private theorem through277 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (34945 + j) ^ 2 +
          refinedSplineSample (34945 + j) * refinedSplineSample (34945 + j + 1))) =
      2028535654181955196092560359831351 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through276]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row277]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check278 :
    refinedCubicEnergyDiff 278 35713 128 (refinedSplineSample 35841) =
      347635924946835775889209487693025 := by
  decide_cbv

private theorem row278 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (35713 + j) ^ 2 +
          refinedSplineSample (35713 + j) * refinedSplineSample (35713 + j + 1))) =
      347635924946835775889209487693025 :=
  ((refined_cubic_energy_diff_eq 278 35713 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check278

private theorem through278 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (34945 + j) ^ 2 +
          refinedSplineSample (34945 + j) * refinedSplineSample (34945 + j + 1))) =
      2376171579128790971981769847524376 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through277]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row278]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check279 :
    refinedCubicEnergyDiff 279 35841 128 (refinedSplineSample 35969) =
      350152661455214909207711054292286 := by
  decide_cbv

private theorem row279 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (35841 + j) ^ 2 +
          refinedSplineSample (35841 + j) * refinedSplineSample (35841 + j + 1))) =
      350152661455214909207711054292286 :=
  ((refined_cubic_energy_diff_eq 279 35841 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check279

private theorem through279 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (34945 + j) ^ 2 +
          refinedSplineSample (34945 + j) * refinedSplineSample (34945 + j + 1))) =
      2726324240584005881189480901816662 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through278]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row279]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_272 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (34945 + j) ^ 2 +
          refinedSplineSample (34945 + j) * refinedSplineSample (34945 + j + 1))) =
      2726324240584005881189480901816662 :=
  through279

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
