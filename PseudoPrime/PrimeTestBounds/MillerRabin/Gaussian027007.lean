/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186GapCurvCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186GapEndpointCert

/-! # The Gaussian and quadratic 027007 prime-base criteria -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked finite interval closes the K186 budget used in the
uniform Korselt triple case. -/
private theorem k186_finite_budget : K186FiniteBudget := by
  exact k186_budget_of_gap_cells k186_gap_left_checked k186_gap_right_checked k186_gap_curv_checked

/-- Under GRH, an odd input greater than one is prime exactly when all
prime bases at most the Gaussian cutoff pass. Join the uniform ranges
before applying the existing nonuniform and low-range criteria. -/
theorem prime_millerRabin_027007_gaussian_criterion
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n : ℕ} (hn : 1 < n)
    (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ gaussianWitnessCutoff (Real.log n) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  exact gaussian_criterion_of_finite_budget k186_finite_budget hn ho hGRH

/-- Under GRH, the same criterion holds with the larger quadratic
cutoff ( max(2,(9090/33659)(log n)^2) ). -/
theorem prime_millerRabin_027007_criterion
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n : ℕ} (hn : 1 < n)
    (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 ((9090 / 33659 : ℝ) * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  exact criterion_027007_of_finite_budget k186_finite_budget hn ho hGRH

/-- Under GRH every odd composite has a rejecting prime through the
quadratic cutoff with coefficient 0.2700614987. Keep the direct radii
throughout the middle, finite high and far ranges. -/
theorem witness_2700614987 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    HasRejectingPrime n (max 2 (0.2700614987 * Real.log n ^ 2)) := by
  let L := Real.log n
  have hscale {t : ℝ} (ht : t ^ 2 ≤ 0.2700614987) :
      (t * L) ^ 2 ≤ max 2 (0.2700614987 * L ^ 2) := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right ht (sq_nonneg L)).trans (le_max_right _ _)
  by_cases hlow : L ≤ 42410
  · exact (witness_269866_to42410 hn ho hc hGRH hlow).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg L)))
  have hL : 42410 ≤ L := (lt_of_not_ge hlow).le
  by_cases hu : UniformKorseltTriple n
  · by_cases hm : L ≤ 7000000
    · exact (uniform_gaussian_middle_raw hn ho hu hGRH ⟨hL, hm⟩).mono
        (hscale (by norm_num only [gaussianDirectScale]))
    have hfarScale := hscale (t := gaussianK186FarScale) (by norm_num only [gaussianK186FarScale])
    by_cases hf : 30000000000000 ≤ L
    · exact (uniform_k186_far_raw hn ho hu hGRH hf).mono hfarScale
    · exact (uniform_k186_finite_raw k186_finite_budget hn ho hu hGRH
        (lt_of_not_ge hm).le (lt_of_not_ge hf).le).mono hfarScale
  exact (quarter_witness_to663 hn ho hc hGRH (Or.inr hu)).mono
    (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg L)))

/-- Under GRH, testing prime bases up to the quadratic cutoff with
coefficient 0.2700614987 characterizes odd primes greater than one. -/
theorem prime_millerRabin_2700614987_criterion
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    (∀ p : ℕ, p.Prime → (p : ℝ) ≤ max 2 (0.2700614987 * Real.log n ^ 2) →
      PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔ n.Prime := by
  refine ⟨fun hpass ↦ ?_, fun hp p hprime hbound ↦
    prime_pass_of_log_sq ho hp hprime
      (hbound.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log (n : ℝ))])))⟩
  by_contra hc
  obtain ⟨p, hp, hb, hf⟩ := witness_2700614987 hn ho hc hGRH
  exact hf (hpass p hp hb)

end PseudoPrime.PrimeTestBounds.MillerRabin
