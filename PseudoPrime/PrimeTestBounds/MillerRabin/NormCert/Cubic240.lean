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
private theorem check240 :
    refinedCubicEnergyDiff 240 30849 128 (refinedSplineSample 30977) =
      207427708573736756657853569593051 := by
  decide_cbv

private theorem row240 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (30849 + j) ^ 2 +
          refinedSplineSample (30849 + j) * refinedSplineSample (30849 + j + 1))) =
      207427708573736756657853569593051 :=
  ((refined_cubic_energy_diff_eq 240 30849 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check240

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check241 :
    refinedCubicEnergyDiff 241 30977 128 (refinedSplineSample 31105) =
      211783697736239999138759624789190 := by
  decide_cbv

private theorem row241 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (30977 + j) ^ 2 +
          refinedSplineSample (30977 + j) * refinedSplineSample (30977 + j + 1))) =
      211783697736239999138759624789190 :=
  ((refined_cubic_energy_diff_eq 241 30977 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check241

private theorem through241 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (30849 + j) ^ 2 +
          refinedSplineSample (30849 + j) * refinedSplineSample (30849 + j + 1))) =
      419211406309976755796613194382241 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row240]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row241]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check242 :
    refinedCubicEnergyDiff 242 31105 128 (refinedSplineSample 31233) =
      216128438109101399247098802764781 := by
  decide_cbv

private theorem row242 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (31105 + j) ^ 2 +
          refinedSplineSample (31105 + j) * refinedSplineSample (31105 + j + 1))) =
      216128438109101399247098802764781 :=
  ((refined_cubic_energy_diff_eq 242 31105 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check242

private theorem through242 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (30849 + j) ^ 2 +
          refinedSplineSample (30849 + j) * refinedSplineSample (30849 + j + 1))) =
      635339844419078155043711997147022 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through241]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row242]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check243 :
    refinedCubicEnergyDiff 243 31233 128 (refinedSplineSample 31361) =
      220459548530237949444490497888014 := by
  decide_cbv

private theorem row243 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (31233 + j) ^ 2 +
          refinedSplineSample (31233 + j) * refinedSplineSample (31233 + j + 1))) =
      220459548530237949444490497888014 :=
  ((refined_cubic_energy_diff_eq 243 31233 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check243

private theorem through243 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (30849 + j) ^ 2 +
          refinedSplineSample (30849 + j) * refinedSplineSample (30849 + j + 1))) =
      855799392949316104488202495035036 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through242]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row243]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check244 :
    refinedCubicEnergyDiff 244 31361 128 (refinedSplineSample 31489) =
      224774775207245068658200008599937 := by
  decide_cbv

private theorem row244 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (31361 + j) ^ 2 +
          refinedSplineSample (31361 + j) * refinedSplineSample (31361 + j + 1))) =
      224774775207245068658200008599937 :=
  ((refined_cubic_energy_diff_eq 244 31361 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check244

private theorem through244 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (30849 + j) ^ 2 +
          refinedSplineSample (30849 + j) * refinedSplineSample (30849 + j + 1))) =
      1080574168156561173146402503634973 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through243]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row244]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check245 :
    refinedCubicEnergyDiff 245 31489 128 (refinedSplineSample 31617) =
      229071960340655288883393750544831 := by
  decide_cbv

private theorem row245 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (31489 + j) ^ 2 +
          refinedSplineSample (31489 + j) * refinedSplineSample (31489 + j + 1))) =
      229071960340655288883393750544831 :=
  ((refined_cubic_energy_diff_eq 245 31489 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check245

private theorem through245 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (30849 + j) ^ 2 +
          refinedSplineSample (30849 + j) * refinedSplineSample (30849 + j + 1))) =
      1309646128497216462029796254179804 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through244]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row245]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check246 :
    refinedCubicEnergyDiff 246 31617 128 (refinedSplineSample 31745) =
      233348956441563062019227594801136 := by
  decide_cbv

private theorem row246 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (31617 + j) ^ 2 +
          refinedSplineSample (31617 + j) * refinedSplineSample (31617 + j + 1))) =
      233348956441563062019227594801136 :=
  ((refined_cubic_energy_diff_eq 246 31617 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check246

private theorem through246 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (30849 + j) ^ 2 +
          refinedSplineSample (30849 + j) * refinedSplineSample (30849 + j + 1))) =
      1542995084938779524049023848980940 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through245]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row246]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check247 :
    refinedCubicEnergyDiff 247 31745 128 (refinedSplineSample 31873) =
      237603656466510080262405167149562 := by
  decide_cbv

private theorem row247 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (31745 + j) ^ 2 +
          refinedSplineSample (31745 + j) * refinedSplineSample (31745 + j + 1))) =
      237603656466510080262405167149562 :=
  ((refined_cubic_energy_diff_eq 247 31745 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check247

private theorem through247 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (30849 + j) ^ 2 +
          refinedSplineSample (30849 + j) * refinedSplineSample (30849 + j + 1))) =
      1780598741405289604311429016130502 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through246]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row247]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_240 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (30849 + j) ^ 2 +
          refinedSplineSample (30849 + j) * refinedSplineSample (30849 + j + 1))) =
      1780598741405289604311429016130502 :=
  through247

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
