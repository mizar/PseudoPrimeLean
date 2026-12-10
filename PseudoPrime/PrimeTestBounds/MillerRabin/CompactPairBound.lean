/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineDirichletFormula
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformKorseltWitness
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianPairCharacterData
import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticTripleConductors
import Mathlib.Data.Nat.Factorization.PrimePow

/-! # Prime-power prefix bounds from compact even tests -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The common archimedean term for a real test in the primitive even
Dirichlet explicit formula at the critical line. -/
noncomputable def compactEvenGamma (f : ℝ → ℝ) : ℝ :=
  ((1 / (2 * Real.pi) : ℝ) •
      AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re

private theorem compact_char_arith_le {d : ℕ} [NeZero d] (hd : 2 ≤ d) {χ : DirichletCharacter ℂ d}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) (heven : χ.Even) {f : ℝ → ℝ} (he : Function.Even f) (hc : Continuous f)
    (hs : HasCompactSupport f) {R K : ℝ} (hR : ∀ x, R < |x| → f x = 0) (hK : 0 ≤ K)
    (hF : ∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2))
    (hpos : ∀ t, 0 ≤ (splineAngularFourier f t).re) :
    (splinePairedArithmetic (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) f).re ≤
      Real.log d * f 0 + compactEvenGamma f := by
  obtain ⟨C, hC⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hs.norm
  have hb (x : ℝ) : |f x| ≤ C := (Real.norm_eq_abs _ ▸ hC (Set.mem_range_self x))
  have hRH := hGRH d χ hp
  have hinv := inv_ne_one.mpr hne
  have h :=
    congrArg Complex.re
      (spline_dirichlet_explicit_formula hd hRH heven hp hne hinv he hc
        (hc.integrable_of_hasCompactSupport hs) hs hR hb hK hF)
  have hz : 0 ≤ (splineDirichletMellinZeros χ f).re := by
    rw [spline_dirichlet_zero_fourier hRH hp hinv he, Complex.ofReal_re]
    exact tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (hpos _)
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero] at h
  exact le_of_le_of_eq (le_add_of_nonneg_left hz) (show _ = _ from h)

private theorem compact_pair_arith_le {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {f : ℝ → ℝ} (he : Function.Even f) (hc : Continuous f) (hs : HasCompactSupport f) {R K X : ℝ}
    (hR : ∀ x, R < |x| → f x = 0) (hK : 0 ≤ K)
    (hF : ∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2))
    (hpos : ∀ t, 0 ≤ (splineAngularFourier f t).re)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    2 *
        (∑' m : ℕ,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            (splinePairTrace hp hq hr m * f (Real.log m))) ≤
      2 * Real.log n / 3 * f 0 + compactEvenGamma f := by
  obtain ⟨hpq, hpr, hqr, ha, hb, hc', _⟩ :=
    pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have hChar {d : ℕ} [NeZero d] (hd : 2 ≤ d) {χ : DirichletCharacter ℂ d}
    (hχ : χ.IsPrimitive ∧ χ ≠ 1 ∧ χ⁻¹ = χ ∧ χ.Even) :=
    compact_char_arith_le hd hGRH hχ.1 hχ.2.1 hχ.2.2.2 he hc hs hR hK hF hpos
  have hAvg := spline_pair_arithmetic_average hp hq hr hR
  dsimp only at hAvg
  rw [hAvg]
  refine
    (div_le_div_of_nonneg_right
          (add_le_add (add_le_add (hChar hpq ha) (hChar hpr hb)) (hChar hqr hc'))
          (by norm_num only)).trans_eq
      ?_
  rw [show
      (Real.log (p * q : ℕ) * f 0 + compactEvenGamma f +
            (Real.log (p * r : ℕ) * f 0 + compactEvenGamma f) +
            (Real.log (q * r : ℕ) * f 0 + compactEvenGamma f)) /
          3 =
        (Real.log (p * q : ℕ) + Real.log (p * r : ℕ) + Real.log (q * r : ℕ)) / 3 * f 0 +
          compactEvenGamma f
      by ring,
    pair_level_log_sum hprod]

private theorem trace_one_of_minFac {p q r : ℕ} (hp : Odd p) (hq : Odd q) (hr : Odd r) {m : ℕ}
    (hm : IsPrimePow m)
    (h :
      NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq) m.minFac = 1 ∧
        NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr) m.minFac = 1 ∧
        NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr) m.minFac = 1) :
    splinePairTrace hp hq hr m = 1 := by
  have hone {d : ℕ} {χ : DirichletCharacter ℂ d} (hχ : χ m.minFac = 1) : χ m = 1 := by
    conv_lhs => rw [← hm.minFac_pow_factorization_eq]
    rw [Nat.cast_pow, map_pow, hχ, one_pow]
  rw [splinePairTrace, hone h.1, hone h.2.1, hone h.2.2, Complex.one_re]
  norm_num only

/-- A normalized nonnegative compact even test with nonnegative Fourier
transform gives a UKT witness when four times its prime-base prefix mass
exceeds its total mass plus twice the logarithm and the archimedean charge.
Prime powers are grouped by their base, so crossing a prime adds its whole
contribution. The finite range must contain the logarithmic support. -/
theorem uniform_witness_of_compact_mass {n N : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {f : ℝ → ℝ} (he : Function.Even f) (hc : Continuous f) (hs : HasCompactSupport f) (h0 : f 0 = 1)
    (hnn : ∀ x, 0 ≤ f x) {R K X : ℝ} (hR : ∀ x, R < |x| → f x = 0)
    (htail : ∀ m : ℕ, N ≤ m → f (Real.log m) = 0) (hK : 0 ≤ K)
    (hF : ∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2))
    (hpos : ∀ t, 0 ≤ (splineAngularFourier f t).re) :
    let W (m : ℕ) := 2 * (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * f (Real.log m)
    2 * Real.log n + 3 * compactEvenGamma f + (∑ m ∈ Finset.range N, W m) <
        4 * (∑ m ∈ (Finset.range N).filter (fun m ↦ (m.minFac : ℝ) ≤ X), W m) →
      HasRejectingPrime n X := by
  classical
  intro W hmass
  by_contra hno
  have hpass (l : ℕ) (hl : l.Prime) (hlx : (l : ℝ) ≤ X) :
    PrimeTest.StrongMillerRabinPass n (l : ZMod n) :=
    Classical.byContradiction fun hf ↦ hno ⟨l, hl, hlx, hf⟩
  refine
    uniform_with_factors hn ho hu (P := False) fun {p q r} _ _ _ _ _ _ _ _ _ _ hprod hp hq hr ↦ ?_
  obtain ⟨_, _, _, _, _, _, hsmall⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have hupper := compact_pair_arith_le hn ho hu hprod hp hq hr hGRH he hc hs hR hK hF hpos hpass
  rw [tsum_eq_sum (s := Finset.range N)
      (fun m hm ↦ by
        rw [htail m (Nat.le_of_not_gt fun h ↦ hm (Finset.mem_range.mpr h)), mul_zero, mul_zero]),
    h0, mul_one] at hupper
  have hcompare :
    (∑ m ∈ Finset.range N, ((if (m.minFac : ℝ) ≤ X then 4 * W m else 0) - W m)) ≤
      ∑ m ∈ Finset.range N,
        3 *
          (2 *
            ((ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
              (splinePairTrace hp hq hr m * f (Real.log m)))) := by
    apply Finset.sum_le_sum
    intro m _
    by_cases hm : ArithmeticFunction.vonMangoldt m = 0
    · simp only [W, hm, zero_div, mul_zero, zero_mul, ite_self, sub_zero, le_refl]
    have hW : 0 ≤ W m :=
      mul_nonneg
        (mul_nonneg (by norm_num only)
          (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)))
        (hnn _)
    by_cases hcut : (m.minFac : ℝ) ≤ X
    · have hpow := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hm
      rw [ite_eq_left hcut,
        trace_one_of_minFac hp hq hr hpow (hsmall _ (Nat.minFac_prime hpow.ne_one) hcut)]
      dsimp only [W]
      exact le_of_eq (by ring)
    · rw [ite_eq_right hcut, zero_sub]
      have ht := mul_le_mul_of_nonneg_right (spline_pair_trace_bounds hp hq hr m).1 hW
      have h3 := mul_le_mul_of_nonneg_left ht (by norm_num only : (0 : ℝ) ≤ 3)
      dsimp only [W] at h3 ⊢
      convert h3 using 1 <;> ring
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum, ←
    Finset.mul_sum] at hcompare
  linarith only [hcompare, hupper, hmass]

end PseudoPrime.PrimeTestBounds.MillerRabin
