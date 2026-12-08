/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.Finite027UnsignedMass
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformKorseltWitness

/-! # Combining the finite 0.27 staircase estimates -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The signed correction contributed by the unshifted autocorrelation of
the 0.27 staircase on its support. The three odd factors specify the pair
trace, and the weight is the Mangoldt function divided by the square root.
The correction enters the upper explicit-formula comparison. -/
public noncomputable def finite027PairCorrection {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : Odd p) (hq : Odd q) (hr : Odd r) : ℝ :=
  -2 *
    ∑ m ∈ Finset.Ioc 1 ⌊Real.exp 28.25⌋₊,
      (splinePairTrace hp hq hr m *
          (Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m))) *
        (ArithmeticFunction.vonMangoldt m / (m : ℝ))

/-- Under GRH, the one-sided Chebyshev bound and the signed-sum comparisons
give a prime witness through the 0.27 cutoff for odd composites with
logarithm at most 300000. The upper comparison uses the actual pair
correction. Its overlap bound follows from the unsigned mass certificate. -/
public theorem witness_027_to300000_of_signed_sums {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 300000)
    (hψ :
      let L := Real.log n
      let X := 0.27 * L ^ 2
      UniformKorseltTriple n → 245354 ≤ L → X - 1.17 * Real.sqrt X ≤ Chebyshev.psi X)
    (hSums :
      let L := Real.log n
      let X := 0.27 * L ^ 2
      UniformKorseltTriple n →
        245354 ≤ L →
        ∀ {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r],
          p.Prime →
            q.Prime →
            r.Prime →
            n = p * q * r →
            ∀ (hp : Odd p) (hq : Odd q) (hr : Odd r),
              (∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
                ∃ N P j : ℝ,
                  0 ≤ N ∧
                    N ≤ 2.13625 ∧
                    0 ≤ j ∧
                    j ≤ 1.370249 ∧
                    P ≤
                      2 * N * L / 3 +
                        (2 * 59.02 / (3 * Real.sqrt 0.2699) + 6 * 2.1 ^ 2 / Real.pi +
                          6000 / Real.sqrt X +
                          finite027PairCorrection hp hq hr) ∧
                    N * 1.2828549921807222 * Real.sqrt X +
                        (j * ((Chebyshev.psi X - X) / Real.sqrt X) - 0.374 - 155 / Real.sqrt X) ≤
                      P) :
    HasRejectingPrime n (max 2 (0.27 * Real.log n ^ 2)) := by
  apply witness_027_to300000_of_balance hn ho hc hGRH hU hψ
  intro L X hu hL hpass
  apply uniform_with_factors hn ho hu
  intro p q r _ _ _ _ hp hq hr _ _ _ hprod hpO hqO hrO
  obtain ⟨N, P, j, hN₀, hN, hj₀, hj, hUpper, hLower⟩ :=
    hSums hu hL hp.out hq.out hr.out hprod hpO hqO hrO hpass
  have hCorr :
    finite027PairCorrection hpO hqO hrO ≤ -144.44 + (8 / 3) * finite027Rho (Real.log X) :=
    finite027_ukt_corr hn ho hu hprod hpO hqO hrO hGRH.riemann ⟨hL, hU⟩ hpass
  refine ⟨N, P, j, finite027PairCorrection hpO hqO hrO + 144.44, hN₀, hN, hj₀, hj, ?_, ?_, hLower⟩
  · linarith only [hCorr]
  · convert hUpper using 1
    ring

end PseudoPrime.PrimeTestBounds.MillerRabin
