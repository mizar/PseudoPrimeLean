/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianDirectMiddleWitness
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK131TailWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCriterion
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8

/-! # Gaussian uniform witnesses through the direct middle range -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The verified Gaussian prefix and direct middle interval supply a
rejecting prime for every odd uniform triple with logarithm from 663 to seven million. -/
theorem uniform_gaussian_through_middle {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hL : Real.log n ∈ Set.Icc (663 : ℝ) 7000000) :
    HasRejectingPrime n (gaussianWitnessCutoff (Real.log n)) := by
  exact
    uniform_gaussian_to_k131_cutoff hn ho hu hL.1 hGRH
      (fun _ hlo ↦ uniform_gaussian_witness_middle hn ho hu hGRH ⟨hlo.le, hL.2⟩)

/-- The translated K141 radius satisfies the coefficient 0.269866 through log 59182.
Compare first with a rational radius slightly below the square root of the coefficient. -/
private theorem k141_shifted_sq_le_269866 {L : ℝ} (hlo : 42411 ≤ L) (hhi : L ≤ 59182) :
    (gaussianDirectScale * (L - 21.425)) ^ 2 ≤ (134933 / 500000 : ℝ) * L ^ 2 := by
  have h₀ : 0 ≤ gaussianDirectScale * (L - 21.425) := by
    dsimp only [gaussianDirectScale]
    linarith only [hlo]
  have h₁ : gaussianDirectScale * (L - 21.425) ≤ 0.5194862847 * L := by
    dsimp only [gaussianDirectScale]
    linarith only [hhi]
  exact
    (pow_le_pow_left₀ h₀ h₁ 2).trans
      (by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg L))

/-- Under GRH the K131 prefix and the shifted K141 comparison supply a rejecting prime
at most max(2, 0.269866 (log n)²) for odd composites through log 59182. -/
theorem witness_269866_to59182 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 59182) :
    HasRejectingPrime n (max 2 (134933 / 500000 * Real.log n ^ 2)) := by
  by_cases hlo : Real.log n ≤ 42411
  · exact witness_269866_to42411 hn ho hc hGRH hlo
  by_cases hu : UniformKorseltTriple n
  · have hL : Real.log n ∈ Set.Icc (42411 : ℝ) 145000 :=
      ⟨(lt_of_not_ge hlo).le, hU.trans (by norm_num only)⟩
    have hw :=
      uniform_gaussian_witness_from_factors hn ho hu
        (fun hprod hp hq hr ↦
          middle_k141_shifted_first_cell hGRH hn ho hu hprod hp hq hr hL
            (by norm_num only : (0 : ℝ) ≤ 21.425) (by norm_num only))
    exact hw.mono ((k141_shifted_sq_le_269866 hL.1 hU).trans (le_max_right _ _))
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- Under GRH, testing prime bases through max(2, 0.269866 (log n)²) characterizes
odd primes greater than one through log 59182. -/
theorem criterion_269866_to59182 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 59182) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (134933 / 500000 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine
    ⟨fun hpass ↦ ?_, fun hp p hprime hbound ↦
      prime_pass_of_log_sq ho hp hprime
        (hbound.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log (n : ℝ))])))⟩
  by_contra hc
  obtain ⟨p, hp, hb, hf⟩ := witness_269866_to59182 hn ho hc hGRH hU
  exact hf (hpass p hp hb)

/-- The translated K141 radius satisfies the coefficient 0.269866 through log 59637.
Compare first with a rational radius slightly below the square root of the coefficient. -/
private theorem k141_shifted_gain_sq_le_269866 {L : ℝ} (hlo : 59182 ≤ L) (hhi : L ≤ 59637) :
    (gaussianDirectScale * (L - 21.59)) ^ 2 ≤ (134933 / 500000 : ℝ) * L ^ 2 := by
  have h₀ : 0 ≤ gaussianDirectScale * (L - 21.59) := by
    dsimp only [gaussianDirectScale]
    linarith only [hlo]
  have h₁ : gaussianDirectScale * (L - 21.59) ≤ 0.5194862847 * L := by
    dsimp only [gaussianDirectScale]
    linarith only [hhi]
  exact
    (pow_le_pow_left₀ h₀ h₁ 2).trans
      (by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg L))

/-- Under GRH the K131 prefix and the shifted K141 comparison supply a rejecting prime
at most max(2, 0.269866 (log n)²) for odd composites through log 59637. -/
theorem witness_269866_to59637 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 59637) :
    HasRejectingPrime n (max 2 (134933 / 500000 * Real.log n ^ 2)) := by
  by_cases hlo : Real.log n ≤ 59182
  · exact witness_269866_to59182 hn ho hc hGRH hlo
  by_cases hu : UniformKorseltTriple n
  · have hL : Real.log n ∈ Set.Icc (42411 : ℝ) 145000 :=
      ⟨(by norm_num only : (42411 : ℝ) ≤ 59182).trans (lt_of_not_ge hlo).le,
        hU.trans (by norm_num only)⟩
    have hgain : (59000 : ℝ) ≤ Real.log n :=
      (by norm_num only : (59000 : ℝ) ≤ 59182).trans (lt_of_not_ge hlo).le
    have hw :=
      uniform_gaussian_witness_from_factors hn ho hu
        (fun hprod hp hq hr ↦
          middle_k141_shifted_first_gain hGRH hn ho hu hprod hp hq hr hL
            (by norm_num only : (0 : ℝ) ≤ 21.59) (by norm_num only) (Or.inr hgain))
    have hb := k141_shifted_gain_sq_le_269866 (lt_of_not_ge hlo).le hU
    exact hw.mono (hb.trans (le_max_right _ _))
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- Under GRH, testing prime bases through max(2, 0.269866 (log n)²) characterizes
odd primes greater than one through log 59637. -/
theorem criterion_269866_to59637 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 59637) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (134933 / 500000 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine
    ⟨fun hpass ↦ ?_, fun hp p hprime hbound ↦
      prime_pass_of_log_sq ho hp hprime
        (hbound.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log (n : ℝ))])))⟩
  by_contra hc
  obtain ⟨p, hp, hb, hf⟩ := witness_269866_to59637 hn ho hc hGRH hU
  exact hf (hpass p hp hb)

/-- The existing K131 prefix and the translated K141 middle comparison
supply a rejecting prime through coefficient 0.269999 up to log 145000. -/
theorem witness_269999_to145000 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 145000) :
    HasRejectingPrime n (max 2 (0.269999 * Real.log n ^ 2)) := by
  by_cases hlow : Real.log n ≤ 59182
  · exact
      (witness_269866_to59182 hn ho hc hGRH hlow).mono
        (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))
  by_cases hu : UniformKorseltTriple n
  · have hL : Real.log n ∈ Set.Icc (42411 : ℝ) 145000 :=
      ⟨(by norm_num only : (42411 : ℝ) ≤ 59182).trans (lt_of_not_ge hlow).le, hU⟩
    have hw :=
      uniform_gaussian_witness_from_factors hn ho hu
        (fun hprod hp hq hr ↦
          middle_k141_shifted_first_cell hGRH hn ho hu hprod hp hq hr hL
            (by norm_num only : (0 : ℝ) ≤ 17) (by norm_num only))
    apply hw.mono
    apply le_trans _ (le_max_right _ _)
    have h₀ : 0 ≤ gaussianDirectScale * (Real.log n - 17) := by
      dsimp only [gaussianDirectScale]
      linarith only [hL.1]
    have h₁ : gaussianDirectScale * (Real.log n - 17) ≤ 0.519614 * Real.log n := by
      dsimp only [gaussianDirectScale]
      linarith only [hU]
    exact
      (pow_le_pow_left₀ h₀ h₁ 2).trans
        (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- Under GRH, coefficient 0.269999 characterizes the odd primes greater
than one whose logarithms are at most 145000. -/
theorem criterion_269999_to145000 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 145000) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.269999 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine
    ⟨fun hpass ↦ ?_, fun hp p hprime hbound ↦
      prime_pass_of_log_sq ho hp hprime
        (hbound.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log (n : ℝ))])))⟩
  by_contra hc
  obtain ⟨p, hp, hb, hf⟩ := witness_269999_to145000 hn ho hc hGRH hU
  exact hf (hpass p hp hb)

/-- The coefficient 0.269999 gives a rejecting prime throughout log n ≤ 75000. -/
theorem witness_269999_to75000 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 75000) :
    HasRejectingPrime n (max 2 (0.269999 * Real.log n ^ 2)) := by
  exact witness_269999_to145000 hn ho hc hGRH (hU.trans (by norm_num only))

/-- The coefficient 0.269999 characterizes odd primes through log 75000 under GRH. -/
theorem criterion_269999_to75000 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 75000) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.269999 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  exact criterion_269999_to145000 hn ho hGRH (hU.trans (by norm_num only))

/-- The first K141 transition interval extends the coefficient 0.269999
rejecting-prime bound through logarithm 179000. -/
theorem witness_269999_to179000 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 179000) :
    HasRejectingPrime n (max 2 (0.269999 * Real.log n ^ 2)) := by
  by_cases hlow : Real.log n ≤ 145000
  · exact witness_269999_to145000 hn ho hc hGRH hlow
  by_cases hu : UniformKorseltTriple n
  · have hL : Real.log n ∈ Set.Icc (145000 : ℝ) 179000 := ⟨(lt_of_not_ge hlow).le, hU⟩
    have hw :=
      uniform_gaussian_witness_from_factors hn ho hu
        (fun hprod hp hq hr ↦ middle_k141_shifted_transition hGRH hn ho hu hprod hp hq hr hL)
    apply hw.mono
    apply le_trans _ (le_max_right _ _)
    have h₀ : 0 ≤ gaussianDirectScale * (Real.log n - 21) := by
      dsimp only [gaussianDirectScale]
      linarith only [hL.1]
    have h₁ : gaussianDirectScale * (Real.log n - 21) ≤ 0.519614 * Real.log n := by
      dsimp only [gaussianDirectScale]
      linarith only [hU]
    exact
      (pow_le_pow_left₀ h₀ h₁ 2).trans
        (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- Under GRH, the coefficient 0.269999 characterizes odd primes greater
than one with logarithm at most 179000. -/
theorem criterion_269999_to179000 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 179000) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.269999 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine
    ⟨fun hpass ↦ ?_, fun hp p hprime hbound ↦
      prime_pass_of_log_sq ho hp hprime
        (hbound.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log (n : ℝ))])))⟩
  by_contra hc
  obtain ⟨p, hp, hb, hf⟩ := witness_269999_to179000 hn ho hc hGRH hU
  exact hf (hpass p hp hb)

/-- The first K141 transition interval extends the coefficient 0.269999
rejecting-prime bound through logarithm 192250. -/
theorem witness_269999_to192250 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 192250) :
    HasRejectingPrime n (max 2 (0.269999 * Real.log n ^ 2)) := by
  by_cases hlow : Real.log n ≤ 145000
  · exact witness_269999_to145000 hn ho hc hGRH hlow
  by_cases hu : UniformKorseltTriple n
  · have hL : Real.log n ∈ Set.Icc (145000 : ℝ) 192250 := ⟨(lt_of_not_ge hlow).le, hU⟩
    have hw :=
      uniform_gaussian_witness_from_factors hn ho hu
        (fun hprod hp hq hr ↦
          middle_k141_shifted_next hGRH hn ho hu hprod hp hq hr hL (δ := 89 / 4) (by norm_num only)
            (by norm_num only))
    apply hw.mono
    apply le_trans _ (le_max_right _ _)
    have h₀ : 0 ≤ gaussianDirectScale * (Real.log n - 89 / 4) := by
      dsimp only [gaussianDirectScale]
      linarith only [hL.1]
    have h₁ : gaussianDirectScale * (Real.log n - 89 / 4) ≤ 0.51961428 * Real.log n := by
      dsimp only [gaussianDirectScale]
      linarith only [hU]
    exact
      (pow_le_pow_left₀ h₀ h₁ 2).trans
        (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- Under GRH, the coefficient 0.269999 characterizes odd primes greater
than one with logarithm at most 192250. -/
theorem criterion_269999_to192250 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 192250) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.269999 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine
    ⟨fun hpass ↦ ?_, fun hp p hprime hbound ↦
      prime_pass_of_log_sq ho hp hprime
        (hbound.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log (n : ℝ))])))⟩
  by_contra hc
  obtain ⟨p, hp, hb, hf⟩ := witness_269999_to192250 hn ho hc hGRH hU
  exact hf (hpass p hp hb)

/-- Restrict the extended rejecting-prime bound to the original endpoint. -/
theorem witness_269999_to189900 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 189900) :
    HasRejectingPrime n (max 2 (0.269999 * Real.log n ^ 2)) :=
  witness_269999_to192250 hn ho hc hGRH (hU.trans (by norm_num only))

/-- Restrict the extended primality criterion to the original endpoint. -/
theorem criterion_269999_to189900 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 189900) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.269999 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime :=
  criterion_269999_to192250 hn ho hGRH (hU.trans (by norm_num only))

/-- The short K141 transition cell extends the coefficient 0.269999
rejecting-prime bound through logarithm 194400. -/
theorem witness_269999_to194400 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 194400) :
    HasRejectingPrime n (max 2 (0.269999 * Real.log n ^ 2)) := by
  by_cases hlow : Real.log n ≤ 192250
  · exact witness_269999_to192250 hn ho hc hGRH hlow
  by_cases hu : UniformKorseltTriple n
  · have hL : Real.log n ∈ Set.Icc (191000 : ℝ) 194400 :=
      ⟨(by norm_num only : (191000 : ℝ) ≤ 192250).trans (lt_of_not_ge hlow).le, hU⟩
    have hw :=
      uniform_gaussian_witness_from_factors hn ho hu
        (fun hprod hp hq hr ↦
          middle_k141_shifted_short hGRH hn ho hu hprod hp hq hr hL (δ := 45 / 2) (by norm_num only)
            (by norm_num only))
    apply hw.mono
    apply le_trans _ (le_max_right _ _)
    have h₀ : 0 ≤ gaussianDirectScale * (Real.log n - 45 / 2) := by
      dsimp only [gaussianDirectScale]
      linarith only [hL.1]
    have h₁ : gaussianDirectScale * (Real.log n - 45 / 2) ≤ 0.51961428 * Real.log n := by
      dsimp only [gaussianDirectScale]
      linarith only [hU]
    exact
      (pow_le_pow_left₀ h₀ h₁ 2).trans
        (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- Under GRH, the coefficient 0.269999 characterizes odd primes greater
than one with logarithm at most 194400. -/
theorem criterion_269999_to194400 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 194400) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.269999 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine
    ⟨fun hpass ↦ ?_, fun hp p hprime hbound ↦
      prime_pass_of_log_sq ho hp hprime
        (hbound.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log (n : ℝ))])))⟩
  by_contra hc
  obtain ⟨p, hp, hb, hf⟩ := witness_269999_to194400 hn ho hc hGRH hU
  exact hf (hpass p hp hb)

/-- The short K141 transition cell extends the coefficient 0.269999
rejecting-prime bound through logarithm 211700. -/
theorem witness_269999_to211700 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 211700) :
    HasRejectingPrime n (max 2 (0.269999 * Real.log n ^ 2)) := by
  by_cases hlow : Real.log n ≤ 194400
  · exact witness_269999_to194400 hn ho hc hGRH hlow
  by_cases hu : UniformKorseltTriple n
  · have hL : Real.log n ∈ Set.Icc (194000 : ℝ) 211700 :=
      ⟨(by norm_num only : (194000 : ℝ) ≤ 194400).trans (lt_of_not_ge hlow).le, hU⟩
    have hw :=
      uniform_gaussian_witness_from_factors hn ho hu
        (fun hprod hp hq hr ↦
          middle_k141_shifted_final hGRH hn ho hu hprod hp hq hr hL (δ := 49 / 2) (by norm_num only)
            (by norm_num only))
    apply hw.mono
    apply le_trans _ (le_max_right _ _)
    have h₀ : 0 ≤ gaussianDirectScale * (Real.log n - 49 / 2) := by
      dsimp only [gaussianDirectScale]
      linarith only [hL.1]
    have h₁ : gaussianDirectScale * (Real.log n - 49 / 2) ≤ 0.51961428 * Real.log n := by
      dsimp only [gaussianDirectScale]
      linarith only [hU]
    exact
      (pow_le_pow_left₀ h₀ h₁ 2).trans
        (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- Under GRH, the coefficient 0.269999 characterizes odd primes greater
than one with logarithm at most 211700. -/
theorem criterion_269999_to211700 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 211700) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.269999 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine
    ⟨fun hpass ↦ ?_, fun hp p hprime hbound ↦
      prime_pass_of_log_sq ho hp hprime
        (hbound.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log (n : ℝ))])))⟩
  by_contra hc
  obtain ⟨p, hp, hb, hf⟩ := witness_269999_to211700 hn ho hc hGRH hU
  exact hf (hpass p hp hb)

/-- The short K141 transition cell extends the coefficient 0.269999
rejecting-prime bound through logarithm 228800. -/
theorem witness_269999_to228800 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 228800) :
    HasRejectingPrime n (max 2 (0.269999 * Real.log n ^ 2)) := by
  by_cases hlow : Real.log n ≤ 211700
  · exact witness_269999_to211700 hn ho hc hGRH hlow
  by_cases hu : UniformKorseltTriple n
  · have hL : Real.log n ∈ Set.Icc (211000 : ℝ) 228800 :=
      ⟨(by norm_num only : (211000 : ℝ) ≤ 211700).trans (lt_of_not_ge hlow).le, hU⟩
    have hw :=
      uniform_gaussian_witness_from_factors hn ho hu
        (fun hprod hp hq hr ↦
          middle_k141_shifted_gamma hGRH hn ho hu hprod hp hq hr hL (δ := 662 / 25)
            (by norm_num only) (by norm_num only))
    apply hw.mono
    apply le_trans _ (le_max_right _ _)
    have h₀ : 0 ≤ gaussianDirectScale * (Real.log n - 662 / 25) := by
      dsimp only [gaussianDirectScale]
      linarith only [hL.1]
    have h₁ : gaussianDirectScale * (Real.log n - 662 / 25) ≤ 0.51961428 * Real.log n := by
      dsimp only [gaussianDirectScale]
      linarith only [hU]
    exact
      (pow_le_pow_left₀ h₀ h₁ 2).trans
        (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- The last K141 cell extends the coefficient 0.269999
rejecting-prime bound through logarithm 239800. -/
theorem witness_269999_to239800 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 239800) :
    HasRejectingPrime n (max 2 (0.269999 * Real.log n ^ 2)) := by
  by_cases hlow : Real.log n ≤ 228800
  · exact witness_269999_to228800 hn ho hc hGRH hlow
  by_cases hu : UniformKorseltTriple n
  · have hL : Real.log n ∈ Set.Icc (228000 : ℝ) 239800 :=
      ⟨(by norm_num only : (228000 : ℝ) ≤ 228800).trans (lt_of_not_ge hlow).le, hU⟩
    have hw :=
      uniform_gaussian_witness_from_factors hn ho hu
        (fun hprod hp hq hr ↦
          middle_k141_shifted_last hGRH hn ho hu hprod hp hq hr
            ⟨hL.1, hL.2.trans (by norm_num only)⟩ (δ := 111 / 4) (by norm_num only)
            (by norm_num only))
    apply hw.mono
    apply le_trans _ (le_max_right _ _)
    have h₀ : 0 ≤ gaussianDirectScale * (Real.log n - 111 / 4) := by
      dsimp only [gaussianDirectScale]
      linarith only [hL.1]
    have h₁ : gaussianDirectScale * (Real.log n - 111 / 4) ≤ 0.51961428 * Real.log n := by
      dsimp only [gaussianDirectScale]
      linarith only [hU]
    exact
      (pow_le_pow_left₀ h₀ h₁ 2).trans
        (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- Under GRH, the coefficient 0.269999 characterizes odd primes greater
than one with logarithm at most 239800. -/
theorem criterion_269999_to239800 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 239800) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.269999 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine
    ⟨fun hpass ↦ ?_, fun hp p hprime hbound ↦
      prime_pass_of_log_sq ho hp hprime
        (hbound.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log (n : ℝ))])))⟩
  by_contra hc
  obtain ⟨p, hp, hb, hf⟩ := witness_269999_to239800 hn ho hc hGRH hU
  exact hf (hpass p hp hb)

/-- The upper part of the last K141 cell extends the coefficient 0.269999
rejecting-prime bound through logarithm 240125. -/
theorem witness_269999_to240125 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 240125) :
    HasRejectingPrime n (max 2 (0.269999 * Real.log n ^ 2)) := by
  by_cases hlow : Real.log n ≤ 239800
  · exact witness_269999_to239800 hn ho hc hGRH hlow
  by_cases hu : UniformKorseltTriple n
  · have hL : Real.log n ∈ Set.Icc (239800 : ℝ) 240125 := ⟨(lt_of_not_ge hlow).le, hU⟩
    have hw :=
      uniform_gaussian_witness_from_factors hn ho hu
        (fun hprod hp hq hr ↦
          middle_k141_shifted_upper_last hGRH hn ho hu hprod hp hq hr hL (δ := 6947 / 250)
            (by norm_num only) (by norm_num only))
    apply hw.mono
    apply le_trans _ (le_max_right _ _)
    have h₀ : 0 ≤ gaussianDirectScale * (Real.log n - 6947 / 250) := by
      dsimp only [gaussianDirectScale]
      linarith only [hL.1]
    have h₁ : gaussianDirectScale * (Real.log n - 6947 / 250) ≤ 0.51961428 * Real.log n := by
      dsimp only [gaussianDirectScale]
      linarith only [hU]
    exact
      (pow_le_pow_left₀ h₀ h₁ 2).trans
        (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- Under GRH, the coefficient 0.269999 characterizes odd primes greater
than one with logarithm at most 240125. -/
theorem criterion_269999_to240125 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 240125) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.269999 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine
    ⟨fun hpass ↦ ?_, fun hp p hprime hbound ↦
      prime_pass_of_log_sq ho hp hprime
        (hbound.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log (n : ℝ))])))⟩
  by_contra hc
  obtain ⟨p, hp, hb, hf⟩ := witness_269999_to240125 hn ho hc hGRH hU
  exact hf (hpass p hp hb)

/-- The narrower K141 tail cell extends the coefficient 0.269999
rejecting-prime bound through logarithm 240900. -/
theorem witness_269999_to240900 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 240900) :
    HasRejectingPrime n (max 2 (0.269999 * Real.log n ^ 2)) := by
  by_cases hlow : Real.log n ≤ 240125
  · exact witness_269999_to240125 hn ho hc hGRH hlow
  by_cases hu : UniformKorseltTriple n
  · have hL : Real.log n ∈ Set.Icc (240125 : ℝ) 240900 := ⟨(lt_of_not_ge hlow).le, hU⟩
    have hw :=
      uniform_gaussian_witness_from_factors hn ho hu
        (fun hprod hp hq hr ↦
          middle_k141_shifted_tail_cell hGRH hn ho hu hprod hp hq hr hL (δ := 697 / 25)
            (by norm_num only) (by norm_num only))
    apply hw.mono
    apply le_trans _ (le_max_right _ _)
    have h₀ : 0 ≤ gaussianDirectScale * (Real.log n - 697 / 25) := by
      dsimp only [gaussianDirectScale]
      linarith only [hL.1]
    have h₁ : gaussianDirectScale * (Real.log n - 697 / 25) ≤ 0.51961428 * Real.log n := by
      dsimp only [gaussianDirectScale]
      linarith only [hU]
    exact
      (pow_le_pow_left₀ h₀ h₁ 2).trans
        (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- Under GRH, the coefficient 0.269999 characterizes odd primes greater
than one with logarithm at most 240900. -/
theorem criterion_269999_to240900 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 240900) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.269999 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine
    ⟨fun hpass ↦ ?_, fun hp p hprime hbound ↦
      prime_pass_of_log_sq ho hp hprime
        (hbound.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log (n : ℝ))])))⟩
  by_contra hc
  obtain ⟨p, hp, hb, hf⟩ := witness_269999_to240900 hn ho hc hGRH hU
  exact hf (hpass p hp hb)

/-- The right-hand K141 cell extends the coefficient 0.2699999
rejecting-prime bound through logarithm 243300. -/
theorem witness_2699999_to243300 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 243300) :
    HasRejectingPrime n (max 2 (0.2699999 * Real.log n ^ 2)) := by
  by_cases hlow : Real.log n ≤ 240900
  · exact
      (witness_269999_to240900 hn ho hc hGRH hlow).mono
        (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))
  by_cases hu : UniformKorseltTriple n
  · have hL : Real.log n ∈ Set.Icc (240900 : ℝ) 243300 := ⟨(lt_of_not_ge hlow).le, hU⟩
    have hw :=
      uniform_gaussian_witness_from_factors hn ho hu
        (fun hprod hp hq hr ↦
          middle_k141_shifted_last hGRH hn ho hu hprod hp hq hr
            ⟨(by norm_num only : (228000 : ℝ) ≤ 240900).trans hL.1, hL.2.trans (by norm_num only)⟩
            (δ := 111 / 4) (by norm_num only) (by norm_num only))
    apply hw.mono
    apply le_trans _ (le_max_right _ _)
    have h₀ : 0 ≤ gaussianDirectScale * (Real.log n - 111 / 4) := by
      dsimp only [gaussianDirectScale]
      linarith only [hL.1]
    have h₁ : gaussianDirectScale * (Real.log n - 111 / 4) ≤ 0.519615145 * Real.log n := by
      dsimp only [gaussianDirectScale]
      linarith only [hU]
    exact
      (pow_le_pow_left₀ h₀ h₁ 2).trans
        (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- Under GRH, the coefficient 0.2699999 characterizes odd primes greater
than one with logarithm at most 243300. -/
theorem criterion_2699999_to243300 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 243300) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.2699999 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine
    ⟨fun hpass ↦ ?_, fun hp p hprime hbound ↦
      prime_pass_of_log_sq ho hp hprime
        (hbound.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log (n : ℝ))])))⟩
  by_contra hc
  obtain ⟨p, hp, hb, hf⟩ := witness_2699999_to243300 hn ho hc hGRH hU
  exact hf (hpass p hp hb)

/-- The right-hand K141 cell extends the coefficient 0.2699999999
rejecting-prime bound through logarithm 243720. -/
theorem witness_2699999999_to243720 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 243720) :
    HasRejectingPrime n (max 2 (0.2699999999 * Real.log n ^ 2)) := by
  by_cases hlow : Real.log n ≤ 243300
  · exact
      (witness_2699999_to243300 hn ho hc hGRH hlow).mono
        (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))
  by_cases hu : UniformKorseltTriple n
  · have hL : Real.log n ∈ Set.Icc (243300 : ℝ) 243720 := ⟨(lt_of_not_ge hlow).le, hU⟩
    have hw :=
      uniform_gaussian_witness_from_factors hn ho hu
        (fun hprod hp hq hr ↦
          middle_k141_shifted_last hGRH hn ho hu hprod hp hq hr
            ⟨(by norm_num only : (228000 : ℝ) ≤ 243300).trans hL.1, hL.2⟩ (δ := 27.752)
            (by norm_num only) (by norm_num only))
    apply hw.mono
    apply le_trans _ (le_max_right _ _)
    have h₀ : 0 ≤ gaussianDirectScale * (Real.log n - 27.752) := by
      dsimp only [gaussianDirectScale]
      linarith only [hL.1]
    have h₁ : gaussianDirectScale * (Real.log n - 27.752) ≤ 0.51961524216 * Real.log n := by
      dsimp only [gaussianDirectScale]
      linarith only [hU]
    exact
      (pow_le_pow_left₀ h₀ h₁ 2).trans
        (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- Under GRH, the coefficient 0.2699999999 characterizes odd primes greater
than one with logarithm at most 243720. -/
theorem criterion_2699999999_to243720 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 243720) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.2699999999 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine
    ⟨fun hpass ↦ ?_, fun hp p hprime hbound ↦
      prime_pass_of_log_sq ho hp hprime
        (hbound.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log (n : ℝ))])))⟩
  by_contra hc
  obtain ⟨p, hp, hb, hf⟩ := witness_2699999999_to243720 hn ho hc hGRH hU
  exact hf (hpass p hp hb)

/-- The right-hand K141 cell extends the coefficient 0.2699999999
rejecting-prime bound through logarithm 243900. -/
theorem witness_2699999999_to243900 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 243900) :
    HasRejectingPrime n (max 2 (0.2699999999 * Real.log n ^ 2)) := by
  by_cases hlow : Real.log n ≤ 243720
  · exact witness_2699999999_to243720 hn ho hc hGRH hlow
  by_cases hu : UniformKorseltTriple n
  · have hL : Real.log n ∈ Set.Icc (243300 : ℝ) 243900 :=
      ⟨(by norm_num only : (243300 : ℝ) ≤ 243720).trans (lt_of_not_ge hlow).le, hU⟩
    have hw :=
      uniform_gaussian_witness_from_factors hn ho hu
        (fun hprod hp hq hr ↦
          middle_k141_shifted_edge hGRH hn ho hu hprod hp hq hr hL (δ := 27.78) (by norm_num only)
            (by norm_num only))
    apply hw.mono
    apply le_trans _ (le_max_right _ _)
    have h₀ : 0 ≤ gaussianDirectScale * (Real.log n - 27.78) := by
      dsimp only [gaussianDirectScale]
      linarith only [hL.1]
    have h₁ : gaussianDirectScale * (Real.log n - 27.78) ≤ 0.51961524216 * Real.log n := by
      dsimp only [gaussianDirectScale]
      linarith only [hU]
    exact
      (pow_le_pow_left₀ h₀ h₁ 2).trans
        (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- Under GRH, the coefficient 0.2699999999 characterizes odd primes greater
than one with logarithm at most 243900. -/
theorem criterion_2699999999_to243900 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 243900) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.2699999999 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine
    ⟨fun hpass ↦ ?_, fun hp p hprime hbound ↦
      prime_pass_of_log_sq ho hp hprime
        (hbound.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log (n : ℝ))])))⟩
  by_contra hc
  obtain ⟨p, hp, hb, hf⟩ := witness_2699999999_to243900 hn ho hc hGRH hU
  exact hf (hpass p hp hb)

/-- The right-hand K141 cell extends the coefficient 0.2699999999
rejecting-prime bound through logarithm 244340. -/
theorem witness_2699999999_to244340 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 244340) :
    HasRejectingPrime n (max 2 (0.2699999999 * Real.log n ^ 2)) := by
  by_cases hlow : Real.log n ≤ 243900
  · exact witness_2699999999_to243900 hn ho hc hGRH hlow
  by_cases hu : UniformKorseltTriple n
  · have hL : Real.log n ∈ Set.Icc (243900 : ℝ) 244340 := ⟨(lt_of_not_ge hlow).le, hU⟩
    have hw :=
      uniform_gaussian_witness_from_factors hn ho hu
        (fun hprod hp hq hr ↦
          middle_k141_shifted_next_edge hGRH hn ho hu hprod hp hq hr hL (δ := 27.823)
            (by norm_num only) (by norm_num only))
    apply hw.mono
    apply le_trans _ (le_max_right _ _)
    have h₀ : 0 ≤ gaussianDirectScale * (Real.log n - 27.823) := by
      dsimp only [gaussianDirectScale]
      linarith only [hL.1]
    have h₁ : gaussianDirectScale * (Real.log n - 27.823) ≤ 0.51961524216 * Real.log n := by
      dsimp only [gaussianDirectScale]
      linarith only [hU]
    exact
      (pow_le_pow_left₀ h₀ h₁ 2).trans
        (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- Under GRH, the coefficient 0.2699999999 characterizes odd primes greater
than one with logarithm at most 244340. -/
theorem criterion_2699999999_to244340 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 244340) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.2699999999 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine
    ⟨fun hpass ↦ ?_, fun hp p hprime hbound ↦
      prime_pass_of_log_sq ho hp hprime
        (hbound.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log (n : ℝ))])))⟩
  by_contra hc
  obtain ⟨p, hp, hb, hf⟩ := witness_2699999999_to244340 hn ho hc hGRH hU
  exact hf (hpass p hp hb)

/-- The right-hand K141 cell extends the coefficient 0.2699999999
rejecting-prime bound through logarithm 245354. -/
theorem witness_2699999999_to245354 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 245354) :
    HasRejectingPrime n (max 2 (0.2699999999 * Real.log n ^ 2)) := by
  by_cases hlow : Real.log n ≤ 244340
  · exact witness_2699999999_to244340 hn ho hc hGRH hlow
  by_cases hu : UniformKorseltTriple n
  · have hL : Real.log n ∈ Set.Icc (244340 : ℝ) 245354 := ⟨(lt_of_not_ge hlow).le, hU⟩
    have hw :=
      uniform_gaussian_witness_from_factors hn ho hu
        (fun hprod hp hq hr ↦
          middle_k141_shifted_euler_edge hGRH hn ho hu hprod hp hq hr hL (δ := 27.9378)
            (by norm_num only) (by norm_num only))
    apply hw.mono
    apply le_trans _ (le_max_right _ _)
    have h₀ : 0 ≤ gaussianDirectScale * (Real.log n - 27.9378) := by
      dsimp only [gaussianDirectScale]
      linarith only [hL.1]
    have h₁ : gaussianDirectScale * (Real.log n - 27.9378) ≤ 0.51961524216 * Real.log n := by
      dsimp only [gaussianDirectScale]
      linarith only [hU]
    exact
      (pow_le_pow_left₀ h₀ h₁ 2).trans
        (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- Under GRH, the coefficient 0.2699999999 characterizes odd primes greater
than one with logarithm at most 245354. -/
theorem criterion_2699999999_to245354 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 245354) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.2699999999 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine
    ⟨fun hpass ↦ ?_, fun hp p hprime hbound ↦
      prime_pass_of_log_sq ho hp hprime
        (hbound.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log (n : ℝ))])))⟩
  by_contra hc
  obtain ⟨p, hp, hb, hf⟩ := witness_2699999999_to245354 hn ho hc hGRH hU
  exact hf (hpass p hp hb)

/-- Under GRH, the extended K141 bound gives a rejecting prime with coefficient
0.2699999999 for odd composites of logarithm at most 245300. -/
theorem witness_2699999999_to245300 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 245300) :
    HasRejectingPrime n (max 2 (0.2699999999 * Real.log n ^ 2)) := by
  exact witness_2699999999_to245354 hn ho hc hGRH (hU.trans (by norm_num only))

/-- Under GRH, the extended K141 criterion tests odd inputs greater than one
with logarithm at most 245300 using coefficient 0.2699999999. -/
theorem criterion_2699999999_to245300 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 245300) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.2699999999 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  exact criterion_2699999999_to245354 hn ho hGRH (hU.trans (by norm_num only))

/-- Under GRH every odd composite with logarithm at most seven million has
a rejecting prime at the smaller quadratic coefficient 0.27006149813.
The K141 and K156 parts share the translation by one hundredth. -/
theorem witness_27006149813_to7000000 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 7000000) :
    HasRejectingPrime n (max 2 (0.27006149813 * Real.log n ^ 2)) := by
  by_cases hl : Real.log n ≤ 245354
  · exact
      (witness_2699999999_to245354 hn ho hc hGRH hl).mono
        (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))
  by_cases hu : UniformKorseltTriple n
  · have hw : HasRejectingPrime n ((gaussianDirectScale * (Real.log n - 1 / 100)) ^ 2) := by
      apply uniform_gaussian_witness_from_factors hn ho hu
      intro p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr
      by_cases h : Real.log n ≤ 400000
      · exact
          middle_k141_shifted_full hGRH hn ho hu hprod hp hq hr
            ⟨(by norm_num only : (42411 : ℝ) ≤ 245354).trans (lt_of_not_ge hl).le, h⟩
      · exact middle_k156_shifted_full hGRH hn ho hu hprod hp hq hr ⟨(lt_of_not_ge h).le, hU⟩
    have h₀ : 0 ≤ gaussianDirectScale * (Real.log n - 1 / 100) := by
      dsimp only [gaussianDirectScale]
      linarith only [lt_of_not_ge hl]
    have h₁ : gaussianDirectScale * (Real.log n - 1 / 100) ≤ 0.5196744155 * Real.log n := by
      dsimp only [gaussianDirectScale]
      linarith only [hU]
    apply hw.mono
    apply le_trans _ (le_max_right _ _)
    exact
      (pow_le_pow_left₀ h₀ h₁ 2).trans
        (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- Under GRH the coefficient 0.27006149813 characterizes odd primes greater
than one with logarithm at most seven million. -/
theorem criterion_27006149813_to7000000 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 7000000) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.27006149813 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine
    ⟨fun hpass ↦ ?_, fun hp p hprime hbound ↦
      prime_pass_of_log_sq ho hp hprime
        (hbound.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log (n : ℝ))])))⟩
  by_contra hc
  obtain ⟨p, hp, hb, hf⟩ := witness_27006149813_to7000000 hn ho hc hGRH hU
  exact hf (hpass p hp hb)

end PseudoPrime.PrimeTestBounds.MillerRabin
