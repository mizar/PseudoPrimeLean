/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterTriangleZeroMass
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticPairSign
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticTripleConductors

/-! # Triangle zero masses for the three Jacobi pair characters -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For two Korselt factors with the same predecessor valuation, small prime
passes bound the zero mass of their Jacobi character at its exact pair conductor. -/
theorem triangle_pair_zero_mass_sharp {n p q : ℕ} [NeZero n] [NeZero p] [NeZero q] [NeZero (p * q)]
    [Fact p.Prime] [Fact q.Prime] [Fact (2 < p)] [Fact (2 < q)] (hn : 1 < n) (ho : Odd n)
    (hs : Squarefree n) (hp : Odd p) (hq : Odd q) (hd : p * q ∣ n) (hk : p - 1 ∣ n - 1)
    (hj : q - 1 ∣ n - 1) (hv : padicValNat 2 (q - 1) = padicValNat 2 (p - 1))
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hb :
      ∀ b : ℕ, b.Prime → b ≤ ⌊Real.exp (5 / 2)⌋₊ → PrimeTest.StrongMillerRabinPass n (b : ZMod n)) :
    let K := LLS.PaperStatements.triangularMellinKernel (by norm_num only : (0 : ℝ) < 5 / 4)
    let χ := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
    (2 / 5) * (∑' ρ : ℂ, ‖K.kernelZeroTerm χ ρ‖) < Real.log (p * q : ℕ) - 2813 / 500 := by
  have hprod :=
    (Fact.out : p.Prime).one_lt.trans_le (Nat.le_mul_of_pos_right p (Fact.out : q.Prime).pos)
  apply
    triangle_zero_mass_of_prime_pass_sharp hprod hGRH (pair_character_primitive hs hd (hp.mul hq))
      (pair_character_ne_one hs hd (hp.mul hq) hprod)
      (NumberTheory.complexJacobiNumeratorCharacter_isQuadratic _ _).inv
      (pair_character_even_of_korselt hn ho hp hq hk hj hv)
  intro b hprime hbound
  exact
    pair_character_nat_eq_one hn ho hp hq ((dvd_mul_right p q).trans hd)
      ((dvd_mul_left q p).trans hd) hd hk hj hv b (hb b hprime hbound)

end PseudoPrime.PrimeTestBounds.MillerRabin
