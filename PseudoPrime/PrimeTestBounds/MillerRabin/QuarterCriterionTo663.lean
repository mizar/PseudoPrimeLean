/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.PairSumWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeLogSquareBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterSmallInputs
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformTo663

/-! # Quarter-square witnesses through logarithm 663 and for nonuniform inputs -/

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

/-- Under GRH, non-UKT odd composites have a rejecting prime base at most
the larger of two and the quarter-square cutoff. The finite small-input
check joins the non-UKT half-line without an upper logarithmic restriction. -/
theorem quarter_nonuniform_witness {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hu : ¬UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    HasRejectingPrime n (max 2 ((1 / 4 : ℝ) * Real.log n ^ 2)) := by
  by_cases h8 : Real.log n ≤ 8
  · exact exists_prime_reject_quarter_small hn ho hc (lt_3000_of_log_le_eight h8)
  exact HasRejectingPrime.mono (quarter_nonuniform_log8 hn ho hc hu hGRH (le_of_not_ge h8))
    (le_max_right _ _)

/-- Under GRH, the small-input check and consecutive UKT intervals give a
quarter-square rejecting prime for odd composite UKT inputs through logarithm 663. -/
theorem quarter_ukt_witness_to663 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hu : UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hln : Real.log n ≤ 663) : HasRejectingPrime n (max 2 ((1 / 4 : ℝ) * Real.log n ^ 2)) := by
  by_cases h8 : Real.log n ≤ 8
  · exact exists_prime_reject_quarter_small hn ho hc (lt_3000_of_log_le_eight h8)
  have hw : HasRejectingPrime n ((Real.log n / 2) ^ 2) :=
    uniform_witness_8_to663 hn ho hu hGRH ⟨le_of_not_ge h8, hln⟩
  rw [show (Real.log n / 2) ^ 2 = (1 / 4 : ℝ) * Real.log n ^ 2 by ring] at hw
  exact hw.mono (le_max_right _ _)

/-- Under GRH, the quarter-square cutoff supplies a prime witness through
log 663 and for every nonuniform odd composite. -/
theorem quarter_witness_to663 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hrange : Real.log n ≤ 663 ∨ ¬UniformKorseltTriple n) :
    HasRejectingPrime n (max 2 ((1 / 4 : ℝ) * Real.log n ^ 2)) := by
  by_cases hu : UniformKorseltTriple n
  · exact quarter_ukt_witness_to663 hn ho hc hu hGRH (hrange.resolve_right (not_not_intro hu))
  exact quarter_nonuniform_witness hn ho hc hu hGRH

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

/-- A quarter-square rejecting prime for each composite input gives a
primality criterion at the same cutoff. The prime direction uses the
existing prime test at the larger log-square cutoff. -/
theorem quarter_criterion_of_witness {n : ℕ} (ho : Odd n)
    (hw : ¬n.Prime → HasRejectingPrime n (max 2 ((1 / 4 : ℝ) * Real.log n ^ 2))) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 ((1 / 4 : ℝ) * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine ⟨fun h ↦ Classical.byContradiction fun hc ↦ ?_, fun hp p hprime hb ↦ ?_⟩
  · obtain ⟨p, hp, hb, hfail⟩ := hw hc
    exact hfail (h p hp hb)
  · exact
      prime_pass_of_log_sq ho hp hprime
        (hb.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log n)])))

/-- Under GRH, prime bases through the quarter-square cutoff characterize
odd primes through logarithm 663. This specializes the common criterion
to the established witness bound at that endpoint. -/
theorem prime_millerRabin_025_L663_criterion
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n : ℕ} (hn : 1 < n)
    (hln : Real.log n ≤ 663) (ho : Odd n) :
    (∀ p : ℕ, p.Prime → (p : ℝ) ≤ max 2 ((1 / 4 : ℝ) * Real.log n ^ 2) →
      PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔ n.Prime :=
  quarter_criterion_of_witness ho fun hc ↦ quarter_witness_to663 hn ho hc hGRH (Or.inl hln)

end PseudoPrime.PrimeTestBounds.MillerRabin
