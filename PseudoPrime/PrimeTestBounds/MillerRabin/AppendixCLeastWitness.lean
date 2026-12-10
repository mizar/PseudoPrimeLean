/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.AppendixCWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8
import PseudoPrime.PrimeTestBounds.MillerRabin.RejectingPrimeStrict

/-! # The Appendix C restriction on the least rejecting prime -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem pass_of_least_ratio {n w : ℕ} {c : ℚ} (hn : 1 < n) (hc : 0 < c)
    (hmin : ∀ l : ℕ, l.Prime → ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) → w ≤ l)
    (hR : (c : ℝ) ≤ (w : ℝ) / Real.log n ^ 2) (l : ℕ) (hl : l.Prime)
    (hlc : (l : ℝ) ≤ (c : ℝ) * Real.log n ^ 2) :
    PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
  by_contra hfail
  have hw := (le_div_iff₀ (sq_pos_of_pos (Real.log_pos (Nat.one_lt_cast.mpr hn)))).mp hR
  have hne := rat_log_sq_ne_nat hn (ne_of_gt hc) l
  exact
    (not_lt_of_ge (Nat.cast_le.mpr (hmin l hl hfail))) ((lt_of_le_of_ne hlc hne.symm).trans_le hw)

private theorem uniform_of_quarter_pass
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hnp : ¬n.Prime) (hL : (8 : ℝ) ≤ Real.log n)
    (hpass :
      ∀ l : ℕ,
        l.Prime →
          (l : ℝ) ≤ (1 / 4 : ℝ) * Real.log n ^ 2 → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    UniformKorseltTriple n := by
  by_contra hnu
  obtain ⟨l, hl, hlc, hfail⟩ := quarter_nonuniform_log8 hn ho hnp hnu hGRH hL
  exact hfail (hpass l hl hlc)

/-- Under GRH, an odd composite with log at least `10 ^ 18` whose least
rejecting prime has ratio at least the indexed Appendix C coefficient is a
uniform Korselt triple with the corresponding strict cofactor lower bound.
Transcendence excludes a prime exactly at the cutoff, so the nonuniform
quarter bound applies also at the first coefficient. The input `w`
may be any lower bound on rejecting primes, in particular the least one. -/
public theorem pair_cofactor_of_least_ratio
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n w : ℕ} (hn : 1 < n)
    (ho : Odd n) (hnp : ¬n.Prime) (hL : (10 : ℝ) ^ 18 ≤ Real.log n) (i : Fin 4)
    (hmin : ∀ l : ℕ, l.Prime → ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) → w ≤ l)
    (hR : ((pairCounterexampleCutoff i).1 : ℝ) ≤ (w : ℝ) / Real.log n ^ 2) :
    UniformKorseltTriple n ∧
      ∃ p q r : ℕ,
        p.Prime ∧
          q.Prime ∧
          r.Prime ∧
          p < q ∧
          q < r ∧
          n = p * q * r ∧
          (n : ℝ) ^ ((pairCounterexampleCutoff i).2 : ℝ) < (((p * q - 1) / (r - 1) : ℕ) : ℝ) := by
  have hc : 0 < (pairCounterexampleCutoff i).1 :=
    Rat.cast_pos.mp ((by norm_num only : (0 : ℝ) < 1 / 4).trans_le (pair_cutoff_ge_quarter i))
  have hpass := pass_of_least_ratio hn hc hmin hR
  have h8 : (8 : ℝ) ≤ Real.log n := (by norm_num only : (8 : ℝ) ≤ 10 ^ 18).trans hL
  have hcut := mul_le_mul_of_nonneg_right (pair_cutoff_ge_quarter i) (sq_nonneg (Real.log n))
  have hu := uniform_of_quarter_pass hGRH hn ho hnp h8 (fun l hl hlc ↦ hpass l hl (hlc.trans hcut))
  obtain ⟨p, q, r, hp, hq, hr, hpq, hqr, hprod⟩ := uniformKorselt_ordered_factors hu
  exact
    ⟨hu, p, q, r, hp, hq, hr, hpq, hqr, hprod,
      pair_cofactor_of_uniform_pass_grh hGRH hprod ho hu hp hq hr hpq hqr hL i hpass⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
