/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.UnitSubsetProduct
import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Squarefree

/-! # GCD and LCM normalization of finite AGP progressions -/

public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- Dividing the modulus cannot increase the totient segment length.
Both the exponent and order divide their counterparts at the larger modulus. -/
theorem totientProductCap_le_of_dvd {A L : ℕ} (hL : 0 < L) (hAL : A ∣ L) :
    totientProductCap A ≤ totientProductCap L := by
  have hA := Nat.pos_of_dvd_of_pos hAL hL
  have hφ := Nat.totient_pos.mpr hL
  have hmDiv := ArithmeticFunction.carmichael_dvd_totient L
  have hm := Nat.pos_of_dvd_of_pos hmDiv hφ
  have hmφ := Nat.le_of_dvd hφ hmDiv
  have h :=
    totientProductCap_le_of_bounds hA (Nat.le_of_dvd hm (ArithmeticFunction.carmichael_dvd hAL))
      (Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd hAL)) hmφ
  let m := ArithmeticFunction.carmichael L
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hratio : 1 ≤ (L.totient : ℝ) / m :=
    (le_div_iff₀ hm₀).mpr
      (by simpa only [one_mul] using (Nat.cast_le.mpr hmφ : (m : ℝ) ≤ L.totient))
  have hnonneg : 0 ≤ (m : ℝ) * Real.log ((L.totient : ℝ) / m) :=
    mul_nonneg hm₀.le (Real.log_nonneg hratio)
  unfold totientProductCap
  change _ ≤ ⌊(m : ℝ) * Real.log ((L.totient : ℝ) / m)⌋₊ + m
  rw [← Nat.floor_add_natCast hnonneg]
  exact h.trans_eq (congrArg Nat.floor (by ring))

/-- Replace a squarefree progression modulus by the lcm of the actual
divisor labels divided by their gcd. The common gcd moves into the
positive quotient, the new modulus still divides `L`, and the singleton
exception is now at the product of the original quotient and the lcm. -/
theorem normalize_progression_divisors {P : Finset ℕ} {L k : ℕ} (d : ℕ → ℕ) (hP : P.Nonempty)
    (hsq : Squarefree L) (hk : 0 < k) (hkL : k.Coprime L) (hd : ∀ p ∈ P, d p ∣ L)
    (hform : ∀ p ∈ P, p = d p * k + 1) :
    let g := P.gcd d
    let M := P.lcm d
    let L' := M / g
    let k' := k * g
    M ∣ L ∧
      g ∣ M ∧
      0 < k' ∧
      Squarefree L' ∧
      L' ∣ L ∧
      k'.Coprime L' ∧
      k' * L' + 1 = k * M + 1 ∧
      (∀ p ∈ P, d p / g ∣ L' ∧ p = (d p / g) * k' + 1) ∧
      ArithmeticFunction.carmichael L' ∣ ArithmeticFunction.carmichael L ∧
      L'.totient ∣ L.totient ∧ totientProductCap L' ≤ totientProductCap L := by
  dsimp only
  let g := P.gcd d
  let M := P.lcm d
  let L' := M / g
  let k' := k * g
  have hL := Nat.pos_of_ne_zero hsq.ne_zero
  have hML : M ∣ L := Finset.lcm_dvd hd
  obtain ⟨p, hp⟩ := hP
  have hgM : g ∣ M := (Finset.gcd_dvd hp).trans (Finset.dvd_lcm hp)
  have hM := Nat.pos_of_dvd_of_pos hML hL
  have hg := Nat.pos_of_dvd_of_pos hgM hM
  have hL'M : L' ∣ M := Nat.div_dvd_of_dvd hgM
  have hL'L := hL'M.trans hML
  have hgCoprime : g.Coprime L' := by
    have he := Nat.gcd_eq_right hgM
    have h := Nat.coprime_div_gcd_of_squarefree (hsq.squarefree_of_dvd hML) (n := g)
    rw [he] at h
    exact h.symm
  have hk'Coprime : k'.Coprime L' :=
    Nat.coprime_mul_iff_left.mpr ⟨hkL.coprime_dvd_right hL'L, hgCoprime⟩
  have he : k' * L' + 1 = k * M + 1 := by
    dsimp only [k', L']
    rw [Nat.mul_assoc, Nat.mul_div_cancel' hgM]
  refine
    ⟨hML, hgM, Nat.mul_pos hk hg, hsq.squarefree_of_dvd hL'L, hL'L, hk'Coprime, he, ?_,
      ArithmeticFunction.carmichael_dvd hL'L, Nat.totient_dvd_of_dvd hL'L,
      totientProductCap_le_of_dvd hL hL'L⟩
  intro p hp
  have hgd : g ∣ d p := Finset.gcd_dvd hp
  have hdM : d p ∣ M := Finset.dvd_lcm hp
  refine ⟨(Nat.div_dvd_div_iff_right hgd hgM).mpr hdM, ?_⟩
  change p = (d p / g) * (k * g) + 1
  calc
    p = d p * k + 1 := hform p hp
    _ = ((d p / g) * g) * k + 1 := by rw [Nat.div_mul_cancel hgd]
    _ = _ := by ring

end PseudoPrime.PrimeTest.MillerRabin.AGP
