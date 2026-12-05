/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.NonUKTIndexBand
import PseudoPrime.PrimeTestBounds.MillerRabin.NonuniformLowFactors
import PseudoPrime.PrimeTestBounds.MillerRabin.PairSumWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeLogSquareBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterSmallInputs
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformTo663

/-! # The quarter-square Miller–Rabin criterion through logarithm 663 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem lt_3000_of_log_le_eight {n : ℕ} (hL : Real.log n ≤ 8) : n < 3000 := by
  by_contra h
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 3000 12 12 (8001 / 1000) (801 / 100) = true by
          decide +kernel)).1
  norm_num only [Rat.cast_ofNat] at hl
  have hm := Real.log_le_log (by norm_num only : (0 : ℝ) < 3000) (Nat.cast_le.mpr (le_of_not_gt h))
  have hstrict : (8 : ℝ) < 8001 / 1000 := by norm_num only
  exact (not_lt_of_ge hL) (hstrict.trans_le (hl.trans hm))

/-- On any interval starting at log 8, the nonuniform quarter-square bound
applies to the four nonuniform factor classes. -/
private theorem quarter_nonuniform_on {b : ℚ} :
    BoundOn (fun n ↦ ¬UniformKorseltTriple n) (1 / 4) 8 b := by
  intro n hn ho hc hu hg hlo _
  simpa only [HasRejectingPrime, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    quarter_nonuniform_log8 hn ho hc hu hg (by simpa only [Rat.cast_ofNat] using hlo)

/-- A uniform Korselt triple is squarefree with three prime factors, so it
cannot have four prime factors counted with multiplicity. -/
private theorem four_not_uniform {n : ℕ} (hn : 1 < n) (hf : FourFactors n)
    (hu : UniformKorseltTriple n) : False :=
  have hcard : n.primeFactors.card = ArithmeticFunction.cardFactors n :=
    List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList (Nat.ne_zero_of_lt hn)).mp hu.1)
  Nat.not_succ_le_self 3 (hf.trans (hcard.symm.trans hu.2.1).le)

/-- On the closed logarithmic interval [8, 663], compose the quarter-square
bound for uniform Korselt triples before combining it with the four bounds
obtained from the nonuniform half-line. -/
private theorem quarter_bound_8_to663 : BoundOn (fun _ ↦ True) (1 / 4) 8 663 :=
  BoundOn.all_types (quarter_nonuniform_on.on_subclass fun _ ↦ SemiFactors.not_uniform)
    (quarter_nonuniform_on.on_subclass fun _ ↦ SquareFactor.not_uniform)
    (fun n hn ho hc hf hg hlo hhi ↦
      quarter_nonuniform_on n hn ho hc (four_not_uniform hn hf) hg hlo hhi)
    (quarter_nonuniform_on.on_subclass fun _ ht ↦ ht.2.2)
    (fun n hn ho _ hu hg hlo hhi ↦ by
      have h :=
        uniform_witness_8_to663 hn ho hu hg
          ⟨by simpa only [Rat.cast_ofNat] using hlo, by simpa only [Rat.cast_ofNat] using hhi⟩
      simpa only [HasRejectingPrime, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
        show (Real.log n / 2) ^ 2 = (1 / 4 : ℝ) * Real.log n ^ 2 by ring] using h)

/-- Under GRH, the quarter-square cutoff supplies a prime witness through
log 663 and for every nonuniform odd composite. -/
theorem quarter_witness_to663 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hrange : Real.log n ≤ 663 ∨ ¬UniformKorseltTriple n) :
    HasRejectingPrime n (max 2 ((1 / 4 : ℝ) * Real.log n ^ 2)) := by
  by_cases h8 : Real.log n ≤ 8
  · exact exists_prime_reject_quarter_small hn ho hc (lt_3000_of_log_le_eight h8)
  have hlo := le_of_not_ge h8
  rcases hrange with hhi | hu
  · have hw :=
      quarter_bound_8_to663 n hn ho hc trivial hGRH (by simpa only [Rat.cast_ofNat] using hlo)
        (by simpa only [Rat.cast_ofNat] using hhi)
    exact
      HasRejectingPrime.mono (by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hw)
        (le_max_right _ _)
  · exact HasRejectingPrime.mono (quarter_nonuniform_log8 hn ho hc hu hGRH hlo) (le_max_right _ _)

/-- Under GRH, combine the established quarter range with inputs having an
actual strict quarter witness, such as a prime from the pair-sum criterion. -/
theorem quarter_witness_to663_or_strict {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (h : (Real.log n ≤ 663 ∨ ¬UniformKorseltTriple n) ∨
      ∃ p : ℕ, p.Prime ∧ (p : ℝ) < (1 / 4 : ℝ) * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n)) :
    HasRejectingPrime n (max 2 ((1 / 4 : ℝ) * Real.log n ^ 2)) :=
  h.elim (quarter_witness_to663 hn ho hc hGRH)
    (fun hw ↦ (hasRejectingPrime_of_strict_quarter hw).mono (le_max_right _ _))

/-- A prime base up to the log-square cutoff or two passes for every odd prime. -/
theorem prime_pass_of_log_sq {n p : ℕ} (ho : Odd n) (hn : n.Prime) (hp : p.Prime)
    (hb : (p : ℝ) ≤ max 2 (Real.log n ^ 2)) : PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  rcases le_max_iff.mp hb with htwo | hlarge
  · have hp2 : p = 2 := Nat.le_antisymm (by exact_mod_cast htwo) hp.two_le
    subst p
    exact
      PrimeTest.strongMillerRabinWithBase_eq_true_iff_pass.mp
        (PrimeTest.strongMillerRabinBase2_of_prime_of_ne_two hn (ho.ne_two_of_dvd_nat dvd_rfl))
  · by_contra hnot
    exact
      no_prime_millerRabin_witness_le_log_sq_of_prime ho hn
        ⟨p, hp, hlarge, PrimeTest.not_strongMillerRabinPass_iff.mp hnot⟩

/-- Under GRH, prime bases through the quarter-square cutoff characterize
odd primes with logarithm at most 663. -/
theorem prime_millerRabin_025_L663_criterion
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n : ℕ} (hn : 1 < n)
    (hln : Real.log n ≤ 663) (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 ((1 / 4 : ℝ) * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine ⟨fun h ↦ Classical.byContradiction fun hc ↦ ?_, fun hp p hprime hb ↦ ?_⟩
  · obtain ⟨p, hp, hb, hfail⟩ := quarter_witness_to663 hn ho hc hGRH (Or.inl hln)
    exact hfail (h p hp hb)
  · exact
      prime_pass_of_log_sq ho hp hprime
        (hb.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log n)])))

end PseudoPrime.PrimeTestBounds.MillerRabin
