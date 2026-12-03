/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianDirectMiddleWitness
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK131TailWitness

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

/-- The existing K131 prefix and the translated K141 middle comparison
supply a rejecting prime through coefficient 0.269999 up to log 145000. -/
theorem witness_269999_to145000 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 145000) :
    HasRejectingPrime n (max 2 (0.269999 * Real.log n ^ 2)) := by
  by_cases hlow : Real.log n ≤ 42411
  · exact
      (witness_269866_to42411 hn ho hc hGRH hlow).mono
        (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))
  by_cases hu : UniformKorseltTriple n
  · have hL : Real.log n ∈ Set.Icc (42411 : ℝ) 145000 := ⟨(lt_of_not_ge hlow).le, hU⟩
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
    (quarter_witness_to663 hn ho hc hGRH (Or.inr hu)).mono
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
    (quarter_witness_to663 hn ho hc hGRH (Or.inr hu)).mono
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
rejecting-prime bound through logarithm 189900. -/
theorem witness_269999_to189900 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 189900) :
    HasRejectingPrime n (max 2 (0.269999 * Real.log n ^ 2)) := by
  by_cases hlow : Real.log n ≤ 145000
  · exact witness_269999_to145000 hn ho hc hGRH hlow
  by_cases hu : UniformKorseltTriple n
  · have hL : Real.log n ∈ Set.Icc (145000 : ℝ) 189900 := ⟨(lt_of_not_ge hlow).le, hU⟩
    have hw :=
      uniform_gaussian_witness_from_factors hn ho hu
        (fun hprod hp hq hr ↦
          middle_k141_shifted_next hGRH hn ho hu hprod hp hq hr hL (δ := 22) (by norm_num only)
            (by norm_num only))
    apply hw.mono
    apply le_trans _ (le_max_right _ _)
    have h₀ : 0 ≤ gaussianDirectScale * (Real.log n - 22) := by
      dsimp only [gaussianDirectScale]
      linarith only [hL.1]
    have h₁ : gaussianDirectScale * (Real.log n - 22) ≤ 0.51961428 * Real.log n := by
      dsimp only [gaussianDirectScale]
      linarith only [hU]
    exact
      (pow_le_pow_left₀ h₀ h₁ 2).trans
        (by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
  exact
    (quarter_witness_to663 hn ho hc hGRH (Or.inr hu)).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- Under GRH, the coefficient 0.269999 characterizes odd primes greater
than one with logarithm at most 189900. -/
theorem criterion_269999_to189900 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 189900) :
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
  obtain ⟨p, hp, hb, hf⟩ := witness_269999_to189900 hn ho hc hGRH hU
  exact hf (hpass p hp hb)

/-- Under GRH every odd composite with logarithm at most seven million has
a rejecting prime at the smaller quadratic coefficient 0.27006149813.
The K141 and K156 parts share the translation by one hundredth. -/
theorem witness_27006149813_to7000000 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hU : Real.log n ≤ 7000000) :
    HasRejectingPrime n (max 2 (0.27006149813 * Real.log n ^ 2)) := by
  by_cases hl : Real.log n ≤ 189900
  · exact
      (witness_269999_to189900 hn ho hc hGRH hl).mono
        (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))
  by_cases hu : UniformKorseltTriple n
  · have hw : HasRejectingPrime n ((gaussianDirectScale * (Real.log n - 1 / 100)) ^ 2) := by
      apply uniform_gaussian_witness_from_factors hn ho hu
      intro p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr
      by_cases h : Real.log n ≤ 400000
      · exact
          middle_k141_shifted_full hGRH hn ho hu hprod hp hq hr
            ⟨(by norm_num only : (42411 : ℝ) ≤ 189900).trans (lt_of_not_ge hl).le, h⟩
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
    (quarter_witness_to663 hn ho hc hGRH (Or.inr hu)).mono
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
