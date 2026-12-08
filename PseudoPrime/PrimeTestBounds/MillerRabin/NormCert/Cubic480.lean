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
private theorem check480 :
    refinedCubicEnergyDiff 480 61569 128 (refinedSplineSample 61697) =
      57688533177946877412893561162994 := by
  decide_cbv

private theorem row480 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (61569 + j) ^ 2 +
          refinedSplineSample (61569 + j) * refinedSplineSample (61569 + j + 1))) =
      57688533177946877412893561162994 :=
  ((refined_cubic_energy_diff_eq 480 61569 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check480

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check481 :
    refinedCubicEnergyDiff 481 61697 128 (refinedSplineSample 61825) =
      56971916683240276076595174071654 := by
  decide_cbv

private theorem row481 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (61697 + j) ^ 2 +
          refinedSplineSample (61697 + j) * refinedSplineSample (61697 + j + 1))) =
      56971916683240276076595174071654 :=
  ((refined_cubic_energy_diff_eq 481 61697 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check481

private theorem through481 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (61569 + j) ^ 2 +
          refinedSplineSample (61569 + j) * refinedSplineSample (61569 + j + 1))) =
      114660449861187153489488735234648 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row480]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row481]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check482 :
    refinedCubicEnergyDiff 482 61825 128 (refinedSplineSample 61953) =
      56264199765199507002433544072721 := by
  decide_cbv

private theorem row482 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (61825 + j) ^ 2 +
          refinedSplineSample (61825 + j) * refinedSplineSample (61825 + j + 1))) =
      56264199765199507002433544072721 :=
  ((refined_cubic_energy_diff_eq 482 61825 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check482

private theorem through482 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (61569 + j) ^ 2 +
          refinedSplineSample (61569 + j) * refinedSplineSample (61569 + j + 1))) =
      170924649626386660491922279307369 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through481]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row482]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check483 :
    refinedCubicEnergyDiff 483 61953 128 (refinedSplineSample 62081) =
      55565272055451819483231795870582 := by
  decide_cbv

private theorem row483 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (61953 + j) ^ 2 +
          refinedSplineSample (61953 + j) * refinedSplineSample (61953 + j + 1))) =
      55565272055451819483231795870582 :=
  ((refined_cubic_energy_diff_eq 483 61953 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check483

private theorem through483 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (61569 + j) ^ 2 +
          refinedSplineSample (61569 + j) * refinedSplineSample (61569 + j + 1))) =
      226489921681838479975154075177951 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through482]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row483]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check484 :
    refinedCubicEnergyDiff 484 62081 128 (refinedSplineSample 62209) =
      54875024867171731885038414402964 := by
  decide_cbv

private theorem row484 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (62081 + j) ^ 2 +
          refinedSplineSample (62081 + j) * refinedSplineSample (62081 + j + 1))) =
      54875024867171731885038414402964 :=
  ((refined_cubic_energy_diff_eq 484 62081 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check484

private theorem through484 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (61569 + j) ^ 2 +
          refinedSplineSample (61569 + j) * refinedSplineSample (61569 + j + 1))) =
      281364946549010211860192489580915 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through483]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row484]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check485 :
    refinedCubicEnergyDiff 485 62209 128 (refinedSplineSample 62337) =
      54193351244346631295075858557385 := by
  decide_cbv

private theorem row485 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (62209 + j) ^ 2 +
          refinedSplineSample (62209 + j) * refinedSplineSample (62209 + j + 1))) =
      54193351244346631295075858557385 :=
  ((refined_cubic_energy_diff_eq 485 62209 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check485

private theorem through485 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (61569 + j) ^ 2 +
          refinedSplineSample (61569 + j) * refinedSplineSample (61569 + j + 1))) =
      335558297793356843155268348138300 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through484]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row485]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check486 :
    refinedCubicEnergyDiff 486 62337 128 (refinedSplineSample 62465) =
      53520145781936287098241297529138 := by
  decide_cbv

private theorem row486 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (62337 + j) ^ 2 +
          refinedSplineSample (62337 + j) * refinedSplineSample (62337 + j + 1))) =
      53520145781936287098241297529138 :=
  ((refined_cubic_energy_diff_eq 486 62337 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check486

private theorem through486 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (61569 + j) ^ 2 +
          refinedSplineSample (61569 + j) * refinedSplineSample (61569 + j + 1))) =
      389078443575293130253509645667438 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through485]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row486]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check487 :
    refinedCubicEnergyDiff 487 62465 128 (refinedSplineSample 62593) =
      52855303970639868625286986843158 := by
  decide_cbv

private theorem row487 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (62465 + j) ^ 2 +
          refinedSplineSample (62465 + j) * refinedSplineSample (62465 + j + 1))) =
      52855303970639868625286986843158 :=
  ((refined_cubic_energy_diff_eq 487 62465 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check487

private theorem through487 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (61569 + j) ^ 2 +
          refinedSplineSample (61569 + j) * refinedSplineSample (61569 + j + 1))) =
      441933747545932998878796632510596 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through486]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row487]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_480 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (61569 + j) ^ 2 +
          refinedSplineSample (61569 + j) * refinedSplineSample (61569 + j + 1))) =
      441933747545932998878796632510596 :=
  through487

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
