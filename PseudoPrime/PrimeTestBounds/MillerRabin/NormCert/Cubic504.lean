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
private theorem check504 :
    refinedCubicEnergyDiff 504 64641 128 (refinedSplineSample 64769) =
      42736700870447372648317176874798 := by
  decide_cbv

private theorem row504 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (64641 + j) ^ 2 +
          refinedSplineSample (64641 + j) * refinedSplineSample (64641 + j + 1))) =
      42736700870447372648317176874798 :=
  ((refined_cubic_energy_diff_eq 504 64641 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check504

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check505 :
    refinedCubicEnergyDiff 505 64769 128 (refinedSplineSample 64897) =
      42205816876929702283898492857640 := by
  decide_cbv

private theorem row505 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (64769 + j) ^ 2 +
          refinedSplineSample (64769 + j) * refinedSplineSample (64769 + j + 1))) =
      42205816876929702283898492857640 :=
  ((refined_cubic_energy_diff_eq 505 64769 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check505

private theorem through505 :
    (∑ j ∈ Finset.range 256,
        (2 * refinedSplineSample (64641 + j) ^ 2 +
          refinedSplineSample (64641 + j) * refinedSplineSample (64641 + j + 1))) =
      84942517747377074932215669732438 := by
  rw [show (256 : ℕ) = 128 + 128 from rfl, Finset.sum_range_add, row504]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row505]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check506 :
    refinedCubicEnergyDiff 506 64897 128 (refinedSplineSample 65025) =
      41681527765238747599886026746427 := by
  decide_cbv

private theorem row506 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (64897 + j) ^ 2 +
          refinedSplineSample (64897 + j) * refinedSplineSample (64897 + j + 1))) =
      41681527765238747599886026746427 :=
  ((refined_cubic_energy_diff_eq 506 64897 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check506

private theorem through506 :
    (∑ j ∈ Finset.range 384,
        (2 * refinedSplineSample (64641 + j) ^ 2 +
          refinedSplineSample (64641 + j) * refinedSplineSample (64641 + j + 1))) =
      126624045512615822532101696478865 := by
  rw [show (384 : ℕ) = 256 + 128 from rfl, Finset.sum_range_add, through505]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row506]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check507 :
    refinedCubicEnergyDiff 507 65025 128 (refinedSplineSample 65153) =
      41163751555174469684960606071224 := by
  decide_cbv

private theorem row507 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (65025 + j) ^ 2 +
          refinedSplineSample (65025 + j) * refinedSplineSample (65025 + j + 1))) =
      41163751555174469684960606071224 :=
  ((refined_cubic_energy_diff_eq 507 65025 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check507

private theorem through507 :
    (∑ j ∈ Finset.range 512,
        (2 * refinedSplineSample (64641 + j) ^ 2 +
          refinedSplineSample (64641 + j) * refinedSplineSample (64641 + j + 1))) =
      167787797067790292217062302550089 := by
  rw [show (512 : ℕ) = 384 + 128 from rfl, Finset.sum_range_add, through506]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row507]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check508 :
    refinedCubicEnergyDiff 508 65153 128 (refinedSplineSample 65281) =
      40652407364880528807509775242137 := by
  decide_cbv

private theorem row508 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (65153 + j) ^ 2 +
          refinedSplineSample (65153 + j) * refinedSplineSample (65153 + j + 1))) =
      40652407364880528807509775242137 :=
  ((refined_cubic_energy_diff_eq 508 65153 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check508

private theorem through508 :
    (∑ j ∈ Finset.range 640,
        (2 * refinedSplineSample (64641 + j) ^ 2 +
          refinedSplineSample (64641 + j) * refinedSplineSample (64641 + j + 1))) =
      208440204432670821024572077792226 := by
  rw [show (640 : ℕ) = 512 + 128 from rfl, Finset.sum_range_add, through507]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row508]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check509 :
    refinedCubicEnergyDiff 509 65281 128 (refinedSplineSample 65409) =
      40147415548762753363863454329002 := by
  decide_cbv

private theorem row509 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (65281 + j) ^ 2 +
          refinedSplineSample (65281 + j) * refinedSplineSample (65281 + j + 1))) =
      40147415548762753363863454329002 :=
  ((refined_cubic_energy_diff_eq 509 65281 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check509

private theorem through509 :
    (∑ j ∈ Finset.range 768,
        (2 * refinedSplineSample (64641 + j) ^ 2 +
          refinedSplineSample (64641 + j) * refinedSplineSample (64641 + j + 1))) =
      248587619981433574388435532121228 := by
  rw [show (768 : ℕ) = 640 + 128 from rfl, Finset.sum_range_add, through508]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row509]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check510 :
    refinedCubicEnergyDiff 510 65409 128 (refinedSplineSample 65537) =
      39648697453496160331495038779248 := by
  decide_cbv

private theorem row510 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (65409 + j) ^ 2 +
          refinedSplineSample (65409 + j) * refinedSplineSample (65409 + j + 1))) =
      39648697453496160331495038779248 :=
  ((refined_cubic_energy_diff_eq 510 65409 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check510

private theorem through510 :
    (∑ j ∈ Finset.range 896,
        (2 * refinedSplineSample (64641 + j) ^ 2 +
          refinedSplineSample (64641 + j) * refinedSplineSample (64641 + j + 1))) =
      288236317434929734719930570900476 := by
  rw [show (896 : ℕ) = 768 + 128 from rfl, Finset.sum_range_add, through509]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row510]
  rfl

-- The kernel evaluates a whole integer block before composing adjacent certificates.
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 1000000 in
private theorem check511 :
    refinedCubicEnergyDiff 511 65537 128 (refinedSplineSample 65665) =
      39156174782423860930542805688039 := by
  decide_cbv

private theorem row511 :
    (∑ j ∈ Finset.range 128,
        (2 * refinedSplineSample (65537 + j) ^ 2 +
          refinedSplineSample (65537 + j) * refinedSplineSample (65537 + j + 1))) =
      39156174782423860930542805688039 :=
  ((refined_cubic_energy_diff_eq 511 65537 128 _).trans
        (refined_cubic_energy_eq (by decide) (by decide) (by decide +kernel)
          (by decide +kernel))).symm.trans
    check511

private theorem through511 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (64641 + j) ^ 2 +
          refinedSplineSample (64641 + j) * refinedSplineSample (64641 + j + 1))) =
      327392492217353595650473376588515 := by
  rw [show (1024 : ℕ) = 896 + 128 from rfl, Finset.sum_range_add, through510]
  simp only [← Nat.add_assoc, Nat.reduceAdd, row511]
  rfl

public section

/-- Exact energy of the cubic cells in the specified consecutive block. -/
theorem refined_cubic_certificate_504 :
    (∑ j ∈ Finset.range 1024,
        (2 * refinedSplineSample (64641 + j) ^ 2 +
          refinedSplineSample (64641 + j) * refinedSplineSample (64641 + j + 1))) =
      327392492217353595650473376588515 :=
  through511

end

end PseudoPrime.PrimeTestBounds.MillerRabin.NormCert
