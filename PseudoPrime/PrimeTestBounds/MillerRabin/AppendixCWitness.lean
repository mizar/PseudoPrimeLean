/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.AppendixCFormulaLimit
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianPairCharacterData
public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
import Mathlib.Data.Nat.Factorization.Induction

/-! # Appendix C cofactor bounds for uniform Korselt triples -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Triviality on the primes through a real cutoff gives triviality on
every positive integer through the same cutoff by multiplicativity. -/
theorem pair_character_one_through {d : ℕ} {X : ℝ} {χ : DirichletCharacter ℂ d}
    (hp : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → χ l = 1) (m : ℕ) : 0 < m → (m : ℝ) ≤ X → χ m = 1 := by
  induction m using Nat.recOnMul with
  | zero => exact fun hm _ ↦ (lt_irrefl 0 hm).elim
  | one => exact fun _ _ ↦ by rw [Nat.cast_one, map_one]
  | prime l hl => exact fun _ hX ↦ hp l hl hX
  | mul a b ha hb =>
    intro hm hX
    have hap := Nat.pos_of_mul_pos_right hm
    have hbp := Nat.pos_of_mul_pos_left hm
    have haX := (Nat.cast_le.mpr (Nat.le_mul_of_pos_right a hbp)).trans hX
    have hbX := (Nat.cast_le.mpr (Nat.le_mul_of_pos_left b hap)).trans hX
    rw [Nat.cast_mul, map_mul, ha hap haX, hb hbp hbX, mul_one]

/-- A prime divisor of an odd modulus cannot be among the prime bases
that all pass strong Miller–Rabin testing through a cutoff. A passing
base is a unit, whereas the divisor is not coprime to the modulus. -/
theorem prime_factor_gt_pass_cutoff {n p : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hpn : p ∣ n) {X : ℝ}
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    X < (p : ℝ) := by
  apply lt_of_not_ge
  intro hpX
  have hu := PrimeTest.strongMillerRabinPass_isUnit hn ho (hpass p hp hpX)
  have hc := (ZMod.isUnit_iff_coprime p n).mp hu
  have hd := Nat.dvd_gcd (dvd_refl p) hpn
  rw [hc.gcd_eq_one] at hd
  exact hp.not_dvd_one hd

/-- For the four Appendix C cutoffs, GRH and universal prime-base
passage give the stated cofactor bound once the analytical upper bound
for a primitive even quadratic character is supplied. The twist is
constructed at the original pair level `p * q`, and its values through
the cutoff are derived from the passage hypothesis. -/
theorem pair_cofactor_of_uniform_pass (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {n p q r : ℕ} (hprod : n = p * q * r) (ho : Odd n) (hu : UniformKorseltTriple n) (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r) (hL : (10 : ℝ) ^ 18 ≤ Real.log n)
    (i : Fin 4)
    (hpass :
      ∀ l : ℕ,
        l.Prime →
          (l : ℝ) ≤ ((pairCounterexampleCutoff i).1 : ℝ) * (Real.log n) ^ 2 →
          PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hupper :
      let X := ((pairCounterexampleCutoff i).1 : ℝ) * (Real.log n) ^ 2
      ∀ [NeZero (p * q)] (χ : DirichletCharacter ℂ (p * q)),
        χ.IsPrimitive →
          χ.Even →
          χ ≠ 1 →
          χ⁻¹ = χ →
          AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ →
          pairPrimeSum X (fun m ↦ (χ m).re) ≤
            (pairKernelMass : ℝ) * Real.log ((p : ℝ) * q) + 50000000000) :
    (n : ℝ) ^ ((pairCounterexampleCutoff i).2 : ℝ) < (((p * q - 1) / (r - 1) : ℕ) : ℝ) := by
  let X := ((pairCounterexampleCutoff i).1 : ℝ) * (Real.log n) ^ 2
  have hpqn : p * q ∣ n := ⟨r, hprod⟩
  have hpn := (dvd_mul_right p q).trans hpqn
  have hqn := (dvd_mul_left q p).trans hpqn
  have hrn : r ∣ n := hprod ▸ dvd_mul_left r (p * q)
  have hnpos : 0 < n := hprod ▸ Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hn : 1 < n := hp.one_lt.trans_le (Nat.le_of_dvd hnpos hpn)
  have hpOdd := hp.odd_of_ne_two (ho.ne_two_of_dvd_nat hpn)
  have hqOdd := hq.odd_of_ne_two (ho.ne_two_of_dvd_nat hqn)
  have hrOdd := hr.odd_of_ne_two (ho.ne_two_of_dvd_nat hrn)
  let : NeZero n := ⟨hnpos.ne'⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero r := ⟨hr.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : Fact r.Prime := ⟨hr⟩
  let : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (ho.ne_two_of_dvd_nat hpn).symm⟩
  let : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le (ho.ne_two_of_dvd_nat hqn).symm⟩
  let : Fact (2 < r) := ⟨lt_of_le_of_ne hr.two_le (ho.ne_two_of_dvd_nat hrn).symm⟩
  let : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  let χ := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hpOdd.mul hqOdd)
  obtain ⟨_, _, _, ⟨hprim, hne, hinv, heven⟩, _, _, hχp⟩ :=
    pair_data_of_uniform_pass hn ho hu hprod hpOdd hqOdd hrOdd X hpass
  have hχnorm (m : ℕ) : -1 ≤ (χ m).re :=
    (abs_le.mp ((Complex.abs_re_le_norm (χ m)).trans (DirichletCharacter.norm_le_one χ _))).1
  have hχsmall (m : ℕ) (hm : 1 ≤ m) (hmX : (m : ℝ) ≤ X) : (χ m).re = 1 := by
    rw [pair_character_one_through (fun l hl hlX ↦ (hχp l hl hlX).1) m (zero_lt_one.trans_le hm)
        hmX,
      Complex.one_re]
  exact
    pair_cofactor_of_prime_upper hGRH.riemann hprod hp.one_lt hpq hqr hr (hu.2.2.1 r hr hrn) hL i
      (fun m ↦ (χ m).re) hχnorm hχsmall (hupper χ hprim heven hne hinv (hGRH _ χ hprim))

/-- Under GRH, passage of every prime base through any of the four
Appendix C cutoffs forces its strict cofactor lower bound for an odd
uniform Korselt triple. The analytical upper bound is proved internally. -/
theorem pair_cofactor_of_uniform_pass_grh
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ}
    (hprod : n = p * q * r) (ho : Odd n) (hu : UniformKorseltTriple n) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : q < r) (hL : (10 : ℝ) ^ 18 ≤ Real.log n) (i : Fin 4)
    (hpass :
      ∀ l : ℕ,
        l.Prime →
          (l : ℝ) ≤ ((pairCounterexampleCutoff i).1 : ℝ) * (Real.log n) ^ 2 →
          PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    (n : ℝ) ^ ((pairCounterexampleCutoff i).2 : ℝ) < (((p * q - 1) / (r - 1) : ℕ) : ℝ) := by
  apply pair_cofactor_of_uniform_pass hGRH hprod ho hu hp hq hr hpq hqr hL i hpass
  intro _ _ χ hprim heven hne _ hRH
  have hle : p * q ≤ n := hprod ▸ Nat.le_mul_of_pos_right (p * q) hr.pos
  have hd : Real.log (↑(p * q) : ℝ) ≤ Real.log n :=
    Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hp.pos hq.pos)) (Nat.cast_le.mpr hle)
  have hq' : 2 ≤ p * q := hp.two_le.trans (Nat.le_mul_of_pos_right p hq.pos)
  have h := pair_dirichlet_cutoff_upper hq' hRH heven hprim hne (pair_cutoff_ge_quarter i) hL hd
  simpa only [Nat.cast_mul] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
