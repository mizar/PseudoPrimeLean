/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeSum
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleDirichlet
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalar
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleOverlapMass
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalar
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeSum
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineZetaFormula
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ReciprocalMangoldtIntervalRH
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineZeroBound
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedWeightedSplineHeights
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedRemainderBound
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineGammaTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Signed upper bound with the middle-interval corrections retained -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The Gamma term at any logarithmic cutoff is the local term at the origin plus
the Gamma kernel integrated against the symmetric second difference of the translated spline. -/
theorem refined_mid_gamma_spatial {e S K : ℝ} (hK : 0 ≤ K)
    (hFourier : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ K / (1 / 4 + t ^ 2)) :
    let F := refinedSplineTranslatedKernel e
    let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S
    ((1 / (2 * Real.pi) : ℝ) •
          AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re =
      ((Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi) * F S +
        ∫ y in Set.Ioi (0 : ℝ), refinedZetaGammaKernel y * (2 * F S - F (S - y) - F (S + y)) := by
  let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S
  have hc : Continuous f := continuous_refined_signed_test e S
  have hi : MeasureTheory.Integrable (fun x ↦ (f x : ℂ)) :=
    (Complex.continuous_ofReal.comp hc).integrable_of_hasCompactSupport
      ((refined_signed_test_compact_at e S).comp_left Complex.ofReal_zero)
  dsimp only
  rw [spline_gamma_pair_re_spatial (spline_signed_test_even _ _) hc hi hK
      (fun t ↦ (refined_signed_fourier_le_corr e S t).trans (hFourier t)),
    refined_mid_test_origin, ← MeasureTheory.integral_const_mul]
  congr 1
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro y _
  dsimp only
  rw [splineSignedTest, refined_shifted_self_convolution, refined_shifted_self_convolution]
  ring

/-- The sum of the pair logarithmic conductors counts each of the three primes twice. -/
private theorem log_pair_conductors {p q r n : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hn : n = p * q * r) :
    (Real.log (p * q : ℕ) + Real.log (p * r : ℕ) + Real.log (q * r : ℕ)) / 3 =
      2 * Real.log n / 3 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  simp only [hn, Nat.cast_mul, Real.log_mul hp hq, Real.log_mul hp hr, Real.log_mul hq hr,
    Real.log_mul (mul_ne_zero hp hq) hr]
  ring

/-- Under GRH and the all-pass hypothesis, compare the signed test to its correlation.
The certified numerical zero budget and the supplied pole bound leave a strict margin
of `153.995` from the sharper correlation zero estimate. The conductor,
signed Gamma, mirror and correlation terms are displayed separately. -/
private theorem refined_mid_prime_upper_terms_sharp {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)]
    [Fact (2 < r)] (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n)
    (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q)
    (hr : Odd r) {X : ℝ}
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hF : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2))
    (hpole :
      (154.19 : ℝ) <
        2 *
          (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re) :
    let S := Real.log X
    let e : ℝ := 155 / 10 ^ 8
    let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S
    refinedMidPrimeSum hp hq hr X <
      2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 +
              (2 * Real.log n / 3) * refinedSplineTranslatedKernel e S +
              ((1 / (2 * Real.pi) : ℝ) •
                  AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re -
            refinedMidMirrorSum hp hq hr X +
          2 * refinedMidCorrDeficit hp hq hr -
        153.995 := by
  obtain ⟨hpq, hpr, hqr, ha, hb, hc, _⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
  let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
  let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
  let e : ℝ := 155 / 10 ^ 8
  let S := Real.log X
  have hK : (0 : ℝ) ≤ 7.44 := by norm_num only
  have za := refined_character_zero_compare hpq (hGRH (p * q) a ha.1) ha.1 ha.2.1 e S hF
  have zb := refined_character_zero_compare hpr (hGRH (p * r) b hb.1) hb.1 hb.2.1 e S hF
  have zc := refined_character_zero_compare hqr (hGRH (q * r) c hc.1) hc.1 hc.2.1 e S hF
  have hsig :=
    refined_signed_pair_with_origin hp hq hr hpq hpr hqr hGRH (e := e) (S := S) hK hF
      ⟨ha.2.2.2, ha.1, ha.2.1⟩ ⟨hb.2.2.2, hb.1, hb.2.1⟩ ⟨hc.2.2.2, hc.1, hc.2.1⟩
  have hcorr := refined_corr_ukt_formula hn ho hu hprod hp hq hr hGRH hK hF hpass
  have hzeta := refined_correlation_zeta_real hGRH.riemann hK hF
  have hzero := refined_correlation_zero_sharp hGRH.riemann
  have hdef := refined_mid_corr_deficit_eq hp hq hr
  dsimp only at hcorr
  dsimp only [a, b, c, S, e] at za zb zc hsig
  rw [refined_mid_even_arithmetic hp hq hr X, log_pair_conductors hprod,
    refined_mid_test_origin] at hsig
  dsimp only
  linarith only [za, zb, zc, hsig, hcorr, hzeta, hzero, hdef, hpole]

/-- Under GRH and the all-pass hypothesis, compare the signed test to its correlation.
The certified numerical zero budget and the supplied pole bound leave a strict margin
of `153.846`. The conductor term, signed Gamma term, mirror sum and correlation deficit
are displayed separately at the actual cutoff. -/
theorem refined_mid_prime_upper_with_terms {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {X : ℝ}
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hF : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2))
    (hpole :
      (154.19 : ℝ) <
        2 *
          (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re) :
    let S := Real.log X
    let e : ℝ := 155 / 10 ^ 8
    let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S
    refinedMidPrimeSum hp hq hr X <
      2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 +
              (2 * Real.log n / 3) * refinedSplineTranslatedKernel e S +
              ((1 / (2 * Real.pi) : ℝ) •
                  AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re -
            refinedMidMirrorSum hp hq hr X +
          2 * refinedMidCorrDeficit hp hq hr -
        153.846 := by
  have h := refined_mid_prime_upper_terms_sharp hGRH hn ho hu hprod hp hq hr hpass hF hpole
  dsimp only at h ⊢
  linarith only [h]

/-- The upper-bound terms other than the pole, the correlation zeros and the trace deficit.
At cutoff `X` these are the conductor contribution, the signed Gamma term and the negative
of the mirror arithmetic sum. -/
noncomputable def refinedMidArchCorrection {p q r : ℕ} (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (n : ℕ) (X : ℝ) : ℝ :=
  let S := Real.log X
  let e : ℝ := 155 / 10 ^ 8
  let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S
  (2 * Real.log n / 3) * refinedSplineTranslatedKernel e S +
      ((1 / (2 * Real.pi) : ℝ) •
          AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re -
    refinedMidMirrorSum hp hq hr X

private theorem mid_decay_weight_start : Real.exp ((66561 : ℝ) / 20480 - 13 / 8) ≤ 5.1 := by
  let x : ℝ := (66561 / 20480 - 13 / 8) / 2
  have hx : 0 ≤ x := by norm_num only [x]
  have h :=
    mid_exp_upper (x := x) (u := 2.258)
      (by
        rw [abs_of_nonneg hx]; norm_num only [x])
      (by
        rw [midExpError, abs_of_nonneg hx]
        norm_num only [x, midExp24, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial])
  calc
    _ = Real.exp ((2 : ℕ) * x) := congrArg Real.exp (by norm_num only [x])
    _ = Real.exp x ^ 2 := Real.exp_natCast_mul 2 x
    _ ≤ (2.258 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_nonneg _) h 2
    _ ≤ _ := by norm_num only

private theorem mid_decay_weighted_sample {i : ℕ} (hi : 66561 ≤ i) (hmax : i ≤ 289280) :
    |(refinedSplineSample i : ℝ) / 10 ^ 15| * Real.exp ((i : ℝ) / 20480 - 13 / 8) ≤ 1.56 := by
  rcases lt_or_eq_of_le hmax with hmax | rfl
  · let b : ℝ := 66561 / 20480 - 13 / 8
    let t : ℝ := (i : ℝ) / 20480 - 13 / 8
    let v : ℝ := -((i : ℝ) - 66561) / 20480
    have habs :
      |(refinedSplineSample i : ℝ) / 10 ^ 15| ≤
        (304696347018533 / 10 ^ 15 : ℝ) * Real.exp v + 10241 / 10 ^ 15 := by
      rw [abs_div, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 10 ^ 15)]
      have hd :=
        div_le_div_of_nonneg_right (refined_decay_sample_exp_bound hi hmax)
          (by norm_num only : (0 : ℝ) ≤ 10 ^ 15)
      convert hd using 1
      dsimp only [v]
      ring
    have hti : (i : ℝ) ≤ 289280 := by exact_mod_cast hmax.le
    have ht : Real.exp t ≤ 3 ^ 13 := by
      calc
        _ ≤ Real.exp 13 :=
          Real.exp_le_exp.mpr
            (by
              dsimp only [t]; linarith only [hti])
        _ = (Real.exp 1) ^ 13 := by
          rw [← Real.exp_natCast_mul]; norm_num only
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
    have hsum : v + t = b := by
      dsimp only [v, t, b]; ring
    calc
      _ ≤ ((304696347018533 / 10 ^ 15 : ℝ) * Real.exp v + 10241 / 10 ^ 15) * Real.exp t :=
        mul_le_mul_of_nonneg_right habs (Real.exp_nonneg _)
      _ = (304696347018533 / 10 ^ 15 : ℝ) * Real.exp b + (10241 / 10 ^ 15) * Real.exp t := by
        rw [add_mul, mul_assoc, ← Real.exp_add, hsum]
      _ ≤ _ := by
        have h₁ :=
          mul_le_mul_of_nonneg_left mid_decay_weight_start
            (by norm_num only : (0 : ℝ) ≤ 304696347018533 / 10 ^ 15)
        have h₂ := mul_le_mul_of_nonneg_left ht (by norm_num only : (0 : ℝ) ≤ 10241 / 10 ^ 15)
        dsimp only [b]
        linarith only [h₁, h₂]
  · rw [refined_spline_end_zero]
    norm_num only [Int.cast_zero, zero_div, abs_zero, zero_mul]

private theorem mid_decay_vertex_near {i : ℕ} (hi : 66561 ≤ i) (hmax : i ≤ 289280) {u : ℝ}
    (hu : u / 2 ≤ (i : ℝ) / 20480 - 13 / 8 + 1 / 20480) :
    |(refinedSplineSample i : ℝ) / 10 ^ 15| * Real.exp (u / 2) ≤ 1.57 := by
  have he : Real.exp (1 / 20480 : ℝ) ≤ 1.001 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num only) (by norm_num only)).trans
      (by norm_num only)
  calc
    _ ≤ |(refinedSplineSample i : ℝ) / 10 ^ 15| * Real.exp ((i : ℝ) / 20480 - 13 / 8 + 1 / 20480) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) (abs_nonneg _)
    _ =
        (|(refinedSplineSample i : ℝ) / 10 ^ 15| * Real.exp ((i : ℝ) / 20480 - 13 / 8)) *
          Real.exp (1 / 20480) :=
      by rw [Real.exp_add, mul_assoc]
    _ ≤ (1.56 : ℝ) * 1.001 :=
      mul_le_mul (mid_decay_weighted_sample hi hmax) he (Real.exp_nonneg _) (by norm_num only)
    _ ≤ _ := by norm_num only

/-- The rounded decay samples and their interpolation have weighted
absolute height at most `1.57` on the right tail. -/
theorem refined_decay_weighted_le_sharp {u : ℝ} (hu : 3.2501 ≤ u) :
    |refinedSplineLinear u| * Real.exp (u / 2) ≤ 1.57 := by
  by_cases h25 : 25 ≤ u
  · rw [refined_spline_linear_zero (Or.inr h25), abs_zero, zero_mul]
    norm_num only
  let z : ℝ := 10240 * (u + 13 / 4)
  have hz₀ : 0 ≤ z := by
    dsimp only [z]; linarith only [hu]
  have hz₁ : z < 289280 := by
    dsimp only [z]; linarith only [lt_of_not_ge h25]
  let i := ⌊z⌋₊
  let t := z - i
  have hi : i < 289280 := (Nat.floor_lt hz₀).mpr hz₁
  have hstart : 66561 ≤ i :=
    (Nat.le_floor_iff hz₀).mpr
      (by
        dsimp only [z]; linarith only [hu])
  have ht₀ : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hz₀)
  have ht₁ : t ≤ 1 :=
    (sub_le_iff_le_add.mpr (by simpa only [add_comm] using (Nat.lt_floor_add_one z).le))
  have hcoord : ((i : ℝ) + t) / 10240 - 13 / 4 = u := by
    dsimp only [t, z]
    ring
  have hparam : u / 2 = ((i : ℝ) + t) / 20480 - 13 / 8 := by linarith only [hcoord]
  have ha := mid_decay_vertex_near hstart hi.le (u := u) (by linarith only [hparam, ht₁])
  have hb :=
    mid_decay_vertex_near (hstart.trans (Nat.le_succ _)) hi (u := u)
      (by
        rw [Nat.cast_succ]
        linarith only [hparam, ht₁])
  have hcell := refined_spline_linear_cell hi ht₀ ht₁
  rw [hcoord] at hcell
  rw [hcell]
  let A : ℝ := (refinedSplineSample i : ℝ) / 10 ^ 15
  let B : ℝ := (refinedSplineSample (i + 1) : ℝ) / 10 ^ 15
  rw [show
      ((1 - t) * (refinedSplineSample i : ℝ) + t * (refinedSplineSample (i + 1) : ℝ)) / 10 ^ 15 =
        (1 - t) * A + t * B
      by
      dsimp only [A, B]; ring]
  have h₀ := abs_add_le ((1 - t) * A) (t * B)
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht₁), abs_of_nonneg ht₀] at h₀
  calc
    _ ≤ ((1 - t) * |A| + t * |B|) * Real.exp (u / 2) :=
      mul_le_mul_of_nonneg_right h₀ (Real.exp_nonneg _)
    _ = (1 - t) * (|A| * Real.exp (u / 2)) + t * (|B| * Real.exp (u / 2)) := by ring
    _ ≤ (1 - t) * 1.57 + t * 1.57 :=
      add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left hb ht₀)
    _ = _ := by ring

/-- On the rounded exponential part of the spline the weighted absolute height
is at most `1.6`. The sample estimate and linear interpolation include the rounding allowance. -/
theorem refined_mid_decay_weighted_le {u : ℝ} (hu : 3.2501 ≤ u) :
    |refinedSplineLinear u| * Real.exp (u / 2) ≤ 1.6 :=
  (refined_decay_weighted_le_sharp hu).trans (by norm_num only)

/-- At correlation arguments at least 23 the shifted factor lies in the
exponential tail. A right endpoint beyond its support bounds the weighted
correlation height by 1.6 times the weighted mass up to that endpoint. -/
theorem refined_corr_height_on_prefix {u b M : ℝ} (hu : 23 ≤ u) (hb : 25 ≤ u + b)
    (hMass : (∫ v in Set.Icc (-(13 / 4) : ℝ) b, |refinedSplineLinear v| * Real.exp (-v / 2)) ≤ M) :
    Real.exp (u / 2) * |refinedSplineCorrelation u| ≤ 1.6 * M := by
  let I : Set ℝ := Set.Icc (-(13 / 4)) b
  let f (v : ℝ) := Real.exp (u / 2) * (refinedSplineLinear v * refinedSplineLinear (u + v))
  let w (v : ℝ) := |refinedSplineLinear v| * Real.exp (-v / 2)
  have hzero (v : ℝ) (hv : v ∉ I) : f v = 0 := by
    have h : ¬(-(13 / 4) : ℝ) ≤ v ∨ ¬v ≤ b := not_and_or.mp hv
    rcases h with h | h
    · have hleft : refinedSplineLinear v = 0 :=
        refined_spline_linear_zero (Or.inl (by linarith only [lt_of_not_ge h]))
      simp only [f, hleft, zero_mul, mul_zero]
    · have hright : 25 ≤ u + v := by linarith only [hb, lt_of_not_ge h]
      simp only [f, refined_spline_linear_zero (Or.inr hright), mul_zero]
  have hρ : Real.exp (u / 2) * refinedSplineCorrelation u = ∫ v in I, f v := by
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      refinedSplineCorrelation]
    dsimp only [f]
    rw [←
      MeasureTheory.integral_neg_eq_self
        (fun v ↦ refinedSplineLinear (-v) * refinedSplineLinear (u - v)) MeasureTheory.volume,
      ← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall fun v ↦ by simp only [neg_neg, sub_neg_eq_add]
  have hw : Continuous w :=
    continuous_refined_spline_linear.abs.mul (Real.continuous_exp.comp (continuous_neg.div_const 2))
  have hi : MeasureTheory.IntegrableOn w I := hw.continuousOn.integrableOn_Icc
  rw [← abs_of_nonneg (Real.exp_nonneg (u / 2)), ← abs_mul, hρ, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ v in I, (1.6 : ℝ) * w v := by
      apply MeasureTheory.norm_integral_le_of_norm_le (hi.const_mul 1.6)
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      apply Filter.Eventually.of_forall
      intro v hv
      have hv₀ := (Set.mem_Icc.mp hv).1
      have htail : 3.2501 ≤ u + v := by linarith only [hu, hv₀]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      calc
        _ = w v * (|refinedSplineLinear (u + v)| * Real.exp ((u + v) / 2)) := by
          rw [show u / 2 = -v / 2 + (u + v) / 2 by ring, Real.exp_add]
          dsimp only [w]
          ring
        _ ≤ _ := by
          rw [mul_comm (1.6 : ℝ)]
          exact
            mul_le_mul_of_nonneg_left (refined_mid_decay_weighted_le htail)
              (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
    _ = 1.6 * ∫ v in I, w v := MeasureTheory.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hMass (by norm_num only)

/-- At correlation arguments at least 23, the mass bound 2.1 on
`[-13/4,2]` yields the weighted correlation height 3.36. -/
theorem refined_mid_corr_height_of_mass
    (hMass : (∫ v in Set.Icc (-(13 / 4) : ℝ) 2, |refinedSplineLinear v| * Real.exp (-v / 2)) ≤ 2.1)
    {u : ℝ} (hu : 23 ≤ u) : Real.exp (u / 2) * |refinedSplineCorrelation u| ≤ 3.36 := by
  exact (refined_corr_height_on_prefix hu (by linarith only [hu]) hMass).trans_eq (by norm_num only)

/-- The signed prime-sum upper bound used in the global witness proof follows from
the weighted absolute overlap mass and the two bounds on the
conductor, Gamma and mirror correction. Under RH the reciprocal Mangoldt interval
bound supplies the arithmetic factor for the trace deficit. -/
theorem refined_mid_prime_upper_of_arch {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {X : ℝ} (hX : 0 < X) (hS : 23 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hF : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2))
    (hpole :
      (154.19 : ℝ) <
        2 *
          (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re)
    (hMass :
      Real.log X < 28.25 →
        (∫ v in Set.Icc (-(13 / 4) : ℝ) 2, |refinedSplineLinear v| * Real.exp (-v / 2)) ≤ 2.1)
    (hArch :
      refinedMidArchCorrection hp hq hr n X ≤
        if Real.log X < 28.25 then 0.146 + 120 / (3 * Real.sqrt 0.2699)
        else 0.046 + (5.12 / (3 * Real.sqrt 0.2699)) * max (50 - Real.log X) 0) :
    refinedMidPrimeSum hp hq hr X ≤
      2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 +
        refinedMidSignedError (Real.log X) := by
  have hmain := refined_mid_prime_upper_with_terms hGRH hn ho hu hprod hp hq hr hpass hF hpole
  dsimp only [refinedMidArchCorrection] at hmain hArch
  by_cases hcut : Real.log X < 28.25
  · have hXle : X ≤ Real.exp (113 / 4) := by
      rw [← Real.exp_log hX]
      exact Real.exp_le_exp.mpr (by linarith only [hcut])
    have hψ :=
      AnalyticNumberTheory.Arithmetic.reciprocal_mangoldt_interval_error hGRH.riemann hX hXle hS
        (by
          rw [Real.log_exp]; norm_num only)
    rw [Real.log_exp] at hψ
    have hDef :=
      refined_mid_corr_deficit_le hn ho hu hprod hp hq hr hX hpass
        (fun _ hu' ↦ refined_mid_corr_height_of_mass (hMass hcut) (hS.trans hu'.1.le))
    simp only [refinedMidSignedError, ite_eq_left hcut] at hArch ⊢
    linarith only [hmain, hDef, hArch, (abs_lt.mp hψ).2]
  · have hDef :=
      refined_mid_corr_deficit_zero hn ho hu hprod hp hq hr hX
        (by linarith only [le_of_not_gt hcut]) hpass
    simp only [refinedMidSignedError, ite_eq_right hcut] at hArch ⊢
    linarith only [hmain, hDef, hArch]

/-- The allowed conductor, Gamma, and mirror correction in the middle upper bound.
The lower branch reserves the reciprocal Mangoldt correction separately. -/
noncomputable def refinedMidArchBudget (S : ℝ) : ℝ :=
  if S < 28.25 then 0.146 + 120 / (3 * Real.sqrt 0.2699)
  else 0.046 + (5.12 / (3 * Real.sqrt 0.2699)) * max (50 - S) 0

/-- The certified overlap mass and the reciprocal Mangoldt bound pay the full
correlation correction. The remaining estimate is the archimedean and mirror budget. -/
theorem refined_mid_prime_upper_certified_mass {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)]
    [Fact (2 < r)] (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n)
    (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q)
    (hr : Odd r) {X : ℝ} (hX : 0 < X) (hS : 23 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hF : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2))
    (hpole :
      (154.19 : ℝ) <
        2 *
          (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re)
    (hArch : refinedMidArchCorrection hp hq hr n X ≤ refinedMidArchBudget (Real.log X)) :
    refinedMidPrimeSum hp hq hr X ≤
      2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 +
        refinedMidSignedError (Real.log X) := by
  exact
    refined_mid_prime_upper_of_arch hGRH hn ho hu hprod hp hq hr hX hS hpass hF hpole
      (fun _ ↦ refined_mid_overlap_mass_certified) hArch

private theorem refined_mid_kernel_weighted (u : ℝ) :
    |refinedSplineTranslatedKernel (155 / 10 ^ 8) u| ≤ 148 * Real.exp (-u / 2) := by
  let e : ℝ := 155 / 10 ^ 8
  have hf :=
    refined_weighted_kernel_le (e := e) (u := u) (by norm_num only : (0 : ℝ) ≤ 2.2)
      (refined_spline_linear_weighted_le refined_weighted_sample)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hf
  have ht : Real.exp (e / 2) ≤ 1.01 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num only [e]) (by norm_num only [e])).trans
      (by norm_num only [e])
  have hb : |refinedSplineTranslatedKernel e u| * Real.exp (u / 2) ≤ 148 := by
    rw [show u / 2 = (u - e) / 2 + e / 2 by ring, Real.exp_add, ← mul_assoc]
    exact (mul_le_mul hf ht (Real.exp_nonneg _) (by norm_num only)).trans (by norm_num only)
  have hd := (le_div_iff₀ (Real.exp_pos (u / 2))).mpr hb
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
  exact hd

private theorem refined_mid_gamma_kernel_le {y : ℝ} (hy : 1 / 2 ≤ y) :
    refinedZetaGammaKernel y ≤ 2 * Real.exp (-y / 2) := by
  have hExp : (2 : ℝ) ≤ Real.exp (2 * y) :=
    (by linarith only [hy] : (2 : ℝ) ≤ 2 * y + 1).trans (Real.add_one_le_exp _)
  have hInv : Real.exp (-2 * y) ≤ 1 / 2 := by
    rw [neg_mul, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num only) hExp
  have hd : 0 < 1 - Real.exp (-2 * y) := by linarith only [hInv]
  unfold refinedZetaGammaKernel
  apply (div_le_iff₀ hd).mpr
  nlinarith only [mul_nonneg (Real.exp_nonneg (-y / 2))
      (show 0 ≤ 1 - 2 * Real.exp (-2 * y) by linarith only [hInv])]

private theorem refined_mid_gamma_band {S y : ℝ} (hy : 1 / 2 ≤ y) :
    |refinedZetaGammaKernel y * refinedSplineTranslatedKernel (155 / 10 ^ 8) (S - y)| ≤
      296 * Real.exp (-S / 2) := by
  have hy₀ := (by norm_num only : (0 : ℝ) < 1 / 2).trans_le hy
  rw [abs_mul, abs_of_nonneg (refined_zeta_gamma_kernel_nonneg hy₀)]
  calc
    _ ≤ (2 * Real.exp (-y / 2)) * (148 * Real.exp (-(S - y) / 2)) :=
      mul_le_mul (refined_mid_gamma_kernel_le hy) (refined_mid_kernel_weighted _) (abs_nonneg _)
        (mul_nonneg (by norm_num only) (Real.exp_nonneg _))
    _ = _ := by
      rw [show
          (2 * Real.exp (-y / 2)) * (148 * Real.exp (-(S - y) / 2)) =
            296 * (Real.exp (-y / 2) * Real.exp (-(S - y) / 2))
          by ring,
        ← Real.exp_add]
      congr 2
      ring

/-- Above the cutoff 28.251 both factors in the translated convolution's overlap
lie in the rounded exponential tail, so the product is bounded by the
square of the weighted tail height times the exact overlap length. -/
private theorem refined_mid_weighted_kernel_edge_sharp {S : ℝ} (hS : 28.251 ≤ S) :
    |refinedSplineTranslatedKernel (155 / 10 ^ 8) S| * Real.exp ((S - 155 / 10 ^ 8) / 2) ≤
      2.4649 * max (50 + 155 / 10 ^ 8 - S) 0 := by
  let e : ℝ := 155 / 10 ^ 8
  change |refinedSplineTranslatedKernel e S| * Real.exp ((S - e) / 2) ≤ 2.4649 * max (50 + e - S) 0
  rcases le_or_gt (50 + e) S with hfar | hnear
  · rw [refined_spline_translated_kernel_zero (Or.inr (by linarith only [hfar])), abs_zero,
      zero_mul, max_eq_right (sub_nonpos.mpr hfar), mul_zero]
  let I := Set.Icc (S - e - 25) (25 : ℝ)
  let f (v : ℝ) :=
    Real.exp ((S - e) / 2) * (refinedSplineLinear v * refinedSplineLinear (S - e - v))
  have hz (v : ℝ) (hv : v ∉ I) : f v = 0 := by
    have h : ¬S - e - 25 ≤ v ∨ ¬v ≤ 25 := not_and_or.mp hv
    rcases h with h | h
    · have hw : 25 ≤ S - e - v := by linarith only [not_le.mp h]
      simp only [f, refined_spline_linear_zero (Or.inr hw), mul_zero]
    · have hv' : 25 ≤ v := (not_le.mp h).le
      simp only [f, refined_spline_linear_zero (Or.inr hv'), zero_mul, mul_zero]
  have hi (v : ℝ) (hv : v ∈ I) : ‖f v‖ ≤ 2.4649 := by
    have ha : 3.2501 ≤ v := by
      have hl := (Set.mem_Icc.mp hv).1
      dsimp only [e] at hl
      linarith only [hl, hS]
    have hb : 3.2501 ≤ S - e - v := by
      have hr := (Set.mem_Icc.mp hv).2
      dsimp only [e]
      linarith only [hr, hS]
    rw [Real.norm_eq_abs]
    dsimp only [f]
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _),
      show (S - e) / 2 = v / 2 + (S - e - v) / 2 by ring, Real.exp_add]
    calc
      _ =
          (|refinedSplineLinear v| * Real.exp (v / 2)) *
            (|refinedSplineLinear (S - e - v)| * Real.exp ((S - e - v) / 2)) :=
        by ring
      _ ≤ (1.57 : ℝ) * 1.57 :=
        mul_le_mul (refined_decay_weighted_le_sharp ha) (refined_decay_weighted_le_sharp hb)
          (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) (by norm_num only)
      _ = _ := by norm_num only
  have hint :=
    MeasureTheory.norm_setIntegral_le_of_norm_le_const (s := I) (μ := MeasureTheory.volume) (f := f)
      isCompact_Icc.measure_lt_top hi
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hz, Real.norm_eq_abs] at hint
  dsimp only [f] at hint
  rw [MeasureTheory.integral_const_mul, ← refinedSplineTranslatedKernel, abs_mul,
    abs_of_nonneg (Real.exp_nonneg _), mul_comm (Real.exp _)] at hint
  have hmeasure : MeasureTheory.volume.real I = max (50 + e - S) 0 := by
    dsimp only [I]
    rw [Real.volume_real_Icc, show (25 : ℝ) - (S - e - 25) = 50 + e - S by ring]
  rw [hmeasure] at hint
  exact hint

/-- The weighted translated kernel is at most 2.56 times its overlap length
at logarithmic cutoffs of at least 28.251. -/
theorem refined_mid_weighted_kernel_edge {S : ℝ} (hS : 28.251 ≤ S) :
    |refinedSplineTranslatedKernel (155 / 10 ^ 8) S| * Real.exp ((S - 155 / 10 ^ 8) / 2) ≤
      2.56 * max (50 + 155 / 10 ^ 8 - S) 0 :=
  (refined_mid_weighted_kernel_edge_sharp hS).trans
    (mul_le_mul_of_nonneg_right (by norm_num only) (le_max_right _ _))

private theorem refined_mid_gamma_band_at_origin {S y : ℝ} (hS : 50 + 155 / 10 ^ 8 ≤ S) (hy : 0 < y)
    (hy₁ : y ≤ 1 / 2) :
    |refinedZetaGammaKernel y * refinedSplineTranslatedKernel (155 / 10 ^ 8) (S - y)| ≤
      296 * Real.exp (-S / 2) := by
  let e : ℝ := 155 / 10 ^ 8
  have hh : 0 < 1 + 2 * y := by linarith only [hy]
  have hInv : Real.exp (-2 * y) ≤ 1 / (1 + 2 * y) := by
    rw [neg_mul, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hh (by simpa only [add_comm] using Real.add_one_le_exp (2 * y))
  have hden : y ≤ 1 - Real.exp (-2 * y) := by
    have hu : 1 / (1 + 2 * y) ≤ 1 - y :=
      (div_le_iff₀ hh).mpr
        (by nlinarith only [mul_nonneg hy.le (show 0 ≤ 1 - 2 * y by linarith only [hy₁])])
    linarith only [hInv.trans hu]
  have hΓ : refinedZetaGammaKernel y ≤ Real.exp (-y / 2) / y :=
    div_le_div_of_nonneg_left (Real.exp_nonneg _) hy hden
  have hcut : 28.251 ≤ S - y := by linarith only [hS, hy₁]
  have hmax : max (50 + e - (S - y)) 0 ≤ y :=
    max_le
      (by
        dsimp only [e]; linarith only [hS])
      hy.le
  have hB :=
    (refined_mid_weighted_kernel_edge hcut).trans
      (mul_le_mul_of_nonneg_left hmax (by norm_num only))
  have he : Real.exp (e / 2) ≤ 1.01 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num only [e]) (by norm_num only [e])).trans
      (by norm_num only [e])
  have hF : |refinedSplineTranslatedKernel e (S - y)| ≤ (3 * y) * Real.exp (-(S - y) / 2) := by
    have hu : |refinedSplineTranslatedKernel e (S - y)| * Real.exp ((S - y) / 2) ≤ 3 * y := by
      rw [show (S - y) / 2 = (S - y - e) / 2 + e / 2 by ring, Real.exp_add, ← mul_assoc]
      exact
        (mul_le_mul hB he (Real.exp_nonneg _) (mul_nonneg (by norm_num only) hy.le)).trans
          (by linarith only [hy])
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr hu
  rw [abs_mul, abs_of_nonneg (refined_zeta_gamma_kernel_nonneg hy)]
  calc
    _ ≤ (Real.exp (-y / 2) / y) * ((3 * y) * Real.exp (-(S - y) / 2)) :=
      mul_le_mul hΓ hF (abs_nonneg _) (div_nonneg (Real.exp_nonneg _) hy.le)
    _ = 3 * Real.exp (-S / 2) := by
      rw [div_eq_mul_inv,
        show
          Real.exp (-y / 2) * y⁻¹ * (3 * y * Real.exp (-(S - y) / 2)) =
            3 * (Real.exp (-y / 2) * Real.exp (-(S - y) / 2)) * (y⁻¹ * y)
          by ring,
        inv_mul_cancel₀ hy.ne', mul_one, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num only) (Real.exp_nonneg _)

private theorem refined_mid_gamma_tail_small {S : ℝ} (hS : 50 + 155 / 10 ^ 8 ≤ S) :
    |∫ y in Set.Ioi (0 : ℝ),
          refinedZetaGammaKernel y * refinedSplineTranslatedKernel (155 / 10 ^ 8) (S - y)| <
      0.046 := by
  let e : ℝ := 155 / 10 ^ 8
  let f (y : ℝ) := refinedZetaGammaKernel y * refinedSplineTranslatedKernel e (S - y)
  let I := Set.Icc (S - 50 - e) (S + 13 / 2 - e)
  have hzero (y : ℝ) (hy : y ∉ I) : f y = 0 := by
    have h := not_and_or.mp hy
    rcases h with h | h
    · have hy' : 50 ≤ S - y - e := by linarith only [not_le.mp h]
      simp only [f, refined_spline_translated_kernel_zero (Or.inr hy'), mul_zero]
    · have hy' : S - y - e ≤ -13 / 2 := by linarith only [not_le.mp h]
      simp only [f, refined_spline_translated_kernel_zero (Or.inl hy'), mul_zero]
  have hnonpos (y : ℝ) (hy : y ∉ Set.Ioi 0) : f y = 0 := by
    have hy₀ : y ≤ 0 := le_of_not_gt hy
    have hu : 50 ≤ S - y - e := by
      dsimp only [e]; linarith only [hy₀, hS]
    simp only [f, refined_spline_translated_kernel_zero (Or.inr hu), mul_zero]
  change |∫ y in Set.Ioi (0 : ℝ), f y| < _
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hnonpos, ←
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← Real.norm_eq_abs]
  have hb :=
    MeasureTheory.norm_setIntegral_le_of_norm_le_const (s := I) (μ := MeasureTheory.volume) (f := f)
      isCompact_Icc.measure_lt_top
      (fun y hy ↦ by
        have hy' := (Set.mem_Icc.mp hy).1
        change S - 50 - e ≤ y at hy'
        dsimp only [e] at hy'
        rw [Real.norm_eq_abs]
        rcases le_or_gt (1 / 2 : ℝ) y with hy | hy
        · exact refined_mid_gamma_band hy
        rcases le_or_gt y 0 with hy₀ | hy₀
        · rw [hnonpos y hy₀.not_gt, abs_zero]
          exact mul_nonneg (by norm_num only) (Real.exp_nonneg _)
        exact refined_mid_gamma_band_at_origin hS hy₀ hy.le)
  have hvol : MeasureTheory.volume.real I = 113 / 2 := by
    dsimp only [I]
    rw [Real.volume_real_Icc, show S + 13 / 2 - e - (S - 50 - e) = 113 / 2 by ring,
      max_eq_left (by norm_num only)]
  rw [hvol] at hb
  have he24 : (2 : ℝ) ^ 24 ≤ Real.exp 24 := by
    calc
      _ ≤ Real.exp 1 ^ 24 := pow_le_pow_left₀ (by norm_num only) Real.exp_one_gt_two.le 24
      _ = Real.exp ((24 : ℕ) * (1 : ℝ)) := (Real.exp_natCast_mul 24 1).symm
      _ = _ := congrArg Real.exp (by norm_num only)
  have hE : Real.exp (-S / 2) ≤ 1 / (2 : ℝ) ^ 24 := by
    calc
      _ ≤ Real.exp (-24) := Real.exp_le_exp.mpr (by linarith only [hS])
      _ = 1 / Real.exp 24 := by rw [Real.exp_neg, one_div]
      _ ≤ _ := one_div_le_one_div_of_le (by norm_num only) he24
  exact hb.trans_lt (by linarith only [hE])

/-- Beyond the right support endpoint, the conductor and mirror terms vanish.
The Gamma bound and the sharper correlation zero estimate then save 153.949
in the signed prime sum. -/
theorem refined_prime_upper_past_support {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {X : ℝ} (hX : 0 < X) (hS : 50 + 155 / 10 ^ 8 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hF : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2))
    (hpole :
      (154.19 : ℝ) <
        2 *
          (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re) :
    refinedMidPrimeSum hp hq hr X ≤
      2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 - 153.949 := by
  have hmain := refined_mid_prime_upper_terms_sharp hGRH hn ho hu hprod hp hq hr hpass hF hpole
  have hdef :=
    refined_mid_corr_deficit_zero hn ho hu hprod hp hq hr hX
      ((by norm_num only : (113 / 4 : ℝ) ≤ 50 + 155 / 10 ^ 8).trans hS) hpass
  have hkernel : refinedSplineTranslatedKernel (155 / 10 ^ 8) (Real.log X) = 0 :=
    refined_spline_translated_kernel_zero (Or.inr (by linarith only [hS]))
  dsimp only at hmain
  rw [hkernel, mul_zero, add_zero, refined_mid_mirror_zero hp hq hr hS, sub_zero,
    refined_signed_gamma_pair_spatial hS (by norm_num only) hF, hdef, mul_zero, add_zero] at hmain
  have hγ := (abs_lt.mp (refined_mid_gamma_tail_small hS)).1
  linarith only [hmain, hγ]

/-- Beyond the right support endpoint the sharper upper bound implies the
original signed prime-sum envelope. -/
theorem refined_mid_prime_upper_past_support {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)]
    [Fact (2 < r)] (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n)
    (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q)
    (hr : Odd r) {X : ℝ} (hX : 0 < X) (hS : 50 + 155 / 10 ^ 8 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hF : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2))
    (hpole :
      (154.19 : ℝ) <
        2 *
          (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re) :
    refinedMidPrimeSum hp hq hr X ≤
      2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 +
        refinedMidSignedError (Real.log X) := by
  have h := refined_prime_upper_past_support hGRH hn ho hu hprod hp hq hr hX hS hpass hF hpole
  unfold refinedMidSignedError
  rw [ite_eq_right (by linarith only [hS]), max_eq_right (by linarith only [hS]), mul_zero,
    add_zero]
  linarith only [h]

/-- At logarithmic cutoffs at least 51 the signed prime sum satisfies the upper
bound of the global comparison. The conductor and mirror terms vanish, and
the weighted kernel bound makes the remaining Gamma correction smaller than
the margin between the certified pole and zero bounds. -/
theorem refined_mid_prime_upper_log51 {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {X : ℝ} (hX : 0 < X) (hS : 51 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hF : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2))
    (hpole :
      (154.19 : ℝ) <
        2 *
          (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re) :
    refinedMidPrimeSum hp hq hr X ≤
      2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 +
        refinedMidSignedError (Real.log X) := by
  exact
    refined_mid_prime_upper_past_support hGRH hn ho hu hprod hp hq hr hX (by linarith only [hS])
      hpass hF hpole

/-- For positive scales, extract the exponential weight used in both middle-range bounds
by taking the square root of `c * L ^ 2`. -/
private theorem middle_exp_weight {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (v : ℝ) :
    2 * L / 3 * v = 2 / (3 * Real.sqrt c) * (v * Real.exp (Real.log (c * L ^ 2) / 2)) := by
  let S := Real.log (c * L ^ 2)
  have hx := mul_pos hc (sq_pos_of_pos hL)
  have hexp : Real.exp (S / 2) = Real.sqrt c * L := by
    rw [← Real.sqrt_sq hL.le, ← Real.sqrt_mul hc.le]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, div_eq_mul_one_div]
  rw [hexp, ← div_div, mul_left_comm v (Real.sqrt c), ← mul_assoc _ (Real.sqrt c),
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hc).ne']
  ring

/-- For logarithmic cutoffs at least 28.251, the conductor correction is
bounded by the main positive-part term and a translation allowance of 0.001. -/
private theorem refined_mid_conductor_edge_sharp {L c : ℝ} (hL : 0 < L) (hc : 0.2699 ≤ c)
    (hS : 28.251 ≤ Real.log (c * L ^ 2)) :
    let S := Real.log (c * L ^ 2)
    (2 * L / 3) * refinedSplineTranslatedKernel (155 / 10 ^ 8) S ≤
      3.164 * max (50 - S) 0 + 0.001 := by
  let e : ℝ := 155 / 10 ^ 8
  let S := Real.log (c * L ^ 2)
  let M := max (50 - S) 0
  let D := max (50 + e - S) 0
  have hc₀ := (by norm_num only : (0 : ℝ) < 0.2699).trans_le hc
  have hr := Real.sqrt_pos.mpr hc₀
  have he : Real.exp (e / 2) ≤ 1 + e :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num only [e]) (by norm_num only [e])).trans
      (by norm_num only [e])
  have hM : M ≤ 22 := max_le (by linarith only [hS] : 50 - S ≤ 22) (by norm_num only)
  have hD : D ≤ M + e :=
    max_le
      (by
        have h := le_max_left (50 - S) 0
        linarith only [h])
      (add_nonneg (le_max_right _ _) (by norm_num only [e]))
  have hprod : Real.exp (e / 2) * D ≤ M + (23 * e + e ^ 2) := by
    calc
      _ ≤ (1 + e) * (M + e) := mul_le_mul he hD (le_max_right _ _) (by norm_num only [e])
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hM (by norm_num only [e] : 0 ≤ e)
        nlinarith only [h]
  have hK := refined_mid_weighted_kernel_edge_sharp hS
  change |refinedSplineTranslatedKernel e S| * Real.exp ((S - e) / 2) ≤ 2.4649 * D at hK
  have hF :
    |refinedSplineTranslatedKernel e S| * Real.exp (S / 2) ≤ 2.4649 * (M + (23 * e + e ^ 2)) := by
    rw [show S / 2 = (S - e) / 2 + e / 2 by ring, Real.exp_add, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _)).trans ?_
    rw [mul_assoc, mul_comm D]
    exact mul_le_mul_of_nonneg_left hprod (by norm_num only)
  let K : ℝ := 4.9298 / (3 * Real.sqrt 0.2699)
  have hKc : (4.9298 : ℝ) / (3 * Real.sqrt c) ≤ K :=
    div_le_div_of_nonneg_left (by norm_num only)
      (mul_pos (by norm_num only) (Real.sqrt_pos.mpr (by norm_num only)))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (by norm_num only))
  have hroot : (0.5195 : ℝ) ≤ Real.sqrt 0.2699 :=
    (Real.le_sqrt (by norm_num only) (by norm_num only)).mpr (by norm_num only)
  have hK0 : K ≤ 3.164 :=
    (div_le_iff₀
          (mul_pos (by norm_num only)
            (Real.sqrt_pos.mpr (by norm_num only : (0 : ℝ) < 0.2699)))).mpr
      (by linarith only [hroot])
  change (2 * L / 3) * refinedSplineTranslatedKernel e S ≤ 3.164 * M + 0.001
  calc
    _ ≤ (2 * L / 3) * |refinedSplineTranslatedKernel e S| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith only [hL])
    _ = (2 / (3 * Real.sqrt c)) * (|refinedSplineTranslatedKernel e S| * Real.exp (S / 2)) := by
      exact middle_exp_weight hc₀ hL _
    _ ≤ (4.9298 / (3 * Real.sqrt c)) * (M + (23 * e + e ^ 2)) := by
      have h :=
        mul_le_mul_of_nonneg_left hF
          (by exact div_nonneg (by norm_num only) (mul_nonneg (by norm_num only) hr.le) :
            (0 : ℝ) ≤ 2 / (3 * Real.sqrt c))
      convert h using 1
      ring
    _ ≤ K * (M + (23 * e + e ^ 2)) :=
      mul_le_mul_of_nonneg_right hKc (add_nonneg (le_max_right _ _) (by norm_num only [e]))
    _ ≤ 3.164 * (M + (23 * e + e ^ 2)) :=
      mul_le_mul_of_nonneg_right hK0 (add_nonneg (le_max_right _ _) (by norm_num only [e]))
    _ ≤ _ := by
      dsimp only [e]
      linarith only

/-- The conductor term above cutoff 28.251 fits the original weighted
overlap budget and its translation allowance. -/
theorem refined_mid_conductor_edge {L c : ℝ} (hL : 0 < L) (hc : 0.2699 ≤ c)
    (hS : 28.251 ≤ Real.log (c * L ^ 2)) :
    let S := Real.log (c * L ^ 2)
    (2 * L / 3) * refinedSplineTranslatedKernel (155 / 10 ^ 8) S ≤
      (5.12 / (3 * Real.sqrt 0.2699)) * max (50 - S) 0 + 0.001 := by
  have hRoot : Real.sqrt 0.2699 ≤ 0.52 := by
    rw [← Real.sqrt_sq (by norm_num only : (0 : ℝ) ≤ 0.52)]
    exact Real.sqrt_le_sqrt (by norm_num only)
  have hK : (3.164 : ℝ) ≤ 5.12 / (3 * Real.sqrt 0.2699) :=
    (le_div_iff₀ (mul_pos (by norm_num only) (Real.sqrt_pos.mpr (by norm_num only)))).mpr
      (by linarith only [hRoot])
  exact
    (refined_mid_conductor_edge_sharp hL hc hS).trans
      (add_le_add (mul_le_mul_of_nonneg_right hK (le_max_right _ _)) le_rfl)

/-- Above logarithmic cutoff 28.251, a Gamma-minus-mirror bound of 0.045
suffices for the archimedean budget at the global coefficients. The conductor
term uses the weighted overlap length and the translation allowance. -/
theorem refined_mid_arch_of_gamma_mirror {n p q r : ℕ} (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {X c : ℝ} (hX : X = c * Real.log n ^ 2) (hL : 0 < Real.log n) (hc : 0.2699 ≤ c)
    (hS : 28.251 ≤ Real.log X)
    (hΓ :
      let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - (155 / 10 ^ 8) / 2)) (Real.log X)
      ((1 / (2 * Real.pi) : ℝ) •
              AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re -
          refinedMidMirrorSum hp hq hr X ≤
        0.045) :
    refinedMidArchCorrection hp hq hr n X ≤ refinedMidArchBudget (Real.log X) := by
  have h :=
    refined_mid_conductor_edge hL hc
      (by
        rw [← hX]; exact hS)
  dsimp only at h hΓ
  rw [← hX] at h
  dsimp only [refinedMidArchCorrection, refinedMidArchBudget]
  rw [ite_eq_right (by linarith only [hS])]
  linarith only [h, hΓ]

private theorem refined_mid_round_nonneg {n : ℤ} {d : ℕ} (hn : 0 ≤ n) (hd : 0 < d) :
    0 ≤ refinedRoundQuotient n d := by
  have he := (abs_le.mp (refined_round_error_le n hd)).1
  have hq : (0 : ℚ) ≤ (n : ℚ) / (d : ℚ) := div_nonneg (by exact_mod_cast hn) (Nat.cast_nonneg _)
  have hh : (-1 : ℚ) < (refinedRoundQuotient n d : ℚ) := by linarith only [he, hq]
  have h : (-1 : ℤ) < refinedRoundQuotient n d := by exact_mod_cast hh
  simpa only [neg_add_cancel] using Int.add_one_le_iff.mpr h

private theorem refined_mid_decay_sample_nonneg {i : ℕ} (hi : 66561 ≤ i) :
    0 ≤ refinedSplineSample i := by
  have h (k : ℕ) : 0 ≤ refinedSplineSample (66561 + k) := by
    induction k with
    | zero =>
      rw [Nat.add_zero, refined_spline_bridge]; decide
    | succ k ih =>
      change 0 ≤ refinedSplineSample ((66561 + k) + 1)
      rcases le_or_gt 289280 ((66561 + k) + 1) with hz | hk
      · rw [refinedSplineSample, ite_eq_left (Or.inr hz)]
      · rw [refined_spline_sample_decay (Nat.le_add_right 66561 k) hk]
        exact refined_mid_round_nonneg (mul_nonneg (by decide) ih) (by decide)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact h k

/-- The rounded decay recurrence and its linear interpolation are nonnegative
on the right tail, including the zero extension past 25. -/
theorem refined_mid_decay_nonneg {u : ℝ} (hu : 3.2501 ≤ u) : 0 ≤ refinedSplineLinear u := by
  by_cases h25 : 25 ≤ u
  · rw [refined_spline_linear_zero (Or.inr h25)]
  let z : ℝ := 10240 * (u + 13 / 4)
  have hz₀ : 0 ≤ z := by
    dsimp only [z]; linarith only [hu]
  have hz₁ : z < 289280 := by
    dsimp only [z]; linarith only [lt_of_not_ge h25]
  let i := ⌊z⌋₊
  let t := z - i
  have hi : i < 289280 := (Nat.floor_lt hz₀).mpr hz₁
  have hstart : 66561 ≤ i :=
    (Nat.le_floor_iff hz₀).mpr
      (by
        dsimp only [z]; linarith only [hu])
  have ht₀ : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hz₀)
  have ht₁ : t ≤ 1 :=
    (sub_le_iff_le_add.mpr (by simpa only [add_comm] using (Nat.lt_floor_add_one z).le))
  have hcoord : ((i : ℝ) + t) / 10240 - 13 / 4 = u := by
    dsimp only [t, z]
    ring
  have hcell := refined_spline_linear_cell hi ht₀ ht₁
  rw [hcoord] at hcell
  rw [hcell]
  exact
    div_nonneg
      (add_nonneg
        (mul_nonneg (sub_nonneg.mpr ht₁) (by exact_mod_cast refined_mid_decay_sample_nonneg hstart))
        (mul_nonneg ht₀
          (by exact_mod_cast refined_mid_decay_sample_nonneg (hstart.trans (Nat.le_succ i)))))
      (by norm_num only)

private theorem refined_mid_kernel_edge_nonneg {S : ℝ} (hS : 28.251 ≤ S) :
    0 ≤ refinedSplineTranslatedKernel (155 / 10 ^ 8) S := by
  unfold refinedSplineTranslatedKernel
  apply MeasureTheory.integral_nonneg
  intro v
  simp only [Pi.zero_apply]
  rcases le_or_gt v 25 with hv | hv
  · rcases le_or_gt (S - 155 / 10 ^ 8 - v) 25 with hw | hw
    · exact
        mul_nonneg (refined_mid_decay_nonneg (by linarith only [hS, hw]))
          (refined_mid_decay_nonneg (by linarith only [hS, hv]))
    · simp only [refined_spline_linear_zero (Or.inr hw.le), mul_zero, le_refl]
  · simp only [refined_spline_linear_zero (Or.inr hv.le), zero_mul, le_refl]

/-- From logarithmic cutoff 28.251, every contributing mirror index lies
inside the tested prime range, and its convolution uses nonnegative tail values. -/
theorem refined_mid_mirror_nonneg {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 0 < X) (hS : 28.251 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    0 ≤ refinedMidMirrorSum hp hq hr X := by
  unfold refinedMidMirrorSum
  apply Finset.sum_nonneg
  intro m hm
  obtain ⟨hm₀, hmhi⟩ := Finset.mem_Ioc.mp hm
  have hmX :=
    ((Nat.le_floor_iff (Real.exp_nonneg _)).mp hmhi).trans
      ((Real.exp_le_exp.mpr (by linarith only [hS])).trans_eq (Real.exp_log hX))
  rw [spline_pair_trace_one hn ho hu hprod hp hq hr hpass hm₀ hmX, one_mul]
  have hlog := Real.log_nonneg (Nat.one_le_cast.mpr hm₀)
  exact
    mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
      (refined_mid_kernel_edge_nonneg (by linarith only [hS, hlog]))

/-- For a passing uniform triple at `S ≥ 28.251`, the conductor and mirror terms
are covered by the archimedean budget once the signed Gamma term is at most 0.045. -/
theorem refined_mid_arch_of_gamma {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) {X c : ℝ} (hX : X = c * Real.log n ^ 2) (hL : 0 < Real.log n)
    (hc : 0.2699 ≤ c) (hS : 28.251 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hΓ :
      let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - (155 / 10 ^ 8) / 2)) (Real.log X)
      ((1 / (2 * Real.pi) : ℝ) •
            AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re ≤
        0.045) :
    refinedMidArchCorrection hp hq hr n X ≤ refinedMidArchBudget (Real.log X) := by
  have hX₀ : 0 < X :=
    hX ▸ mul_pos ((by norm_num only : (0 : ℝ) < 0.2699).trans_le hc) (sq_pos_of_pos hL)
  have hm := refined_mid_mirror_nonneg hn ho hu hprod hp hq hr hX₀ hS hpass
  exact refined_mid_arch_of_gamma_mirror hp hq hr hX hL hc hS ((sub_le_self _ hm).trans hΓ)

/-- Above logarithmic cutoff 28.251, the certified tail and Gamma bound
give a signed prime-sum correction of `-153.949 + 3.164 max (50 - log X) 0`.
The mirror is nonnegative and the correlation deficit vanishes. -/
theorem refined_mid_prime_upper_high_sharp {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {X c : ℝ} (hX : X = c * Real.log n ^ 2) (hL : 0 < Real.log n) (hc : 0.2699 ≤ c)
    (hS : 28.251 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hF : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2))
    (hpole :
      (154.19 : ℝ) <
        2 *
          (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re)
    (hΓ :
      let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - (155 / 10 ^ 8) / 2)) (Real.log X)
      ((1 / (2 * Real.pi) : ℝ) •
            AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re ≤
        0.045) :
    refinedMidPrimeSum hp hq hr X ≤
      2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 - 153.949 +
        3.164 * max (50 - Real.log X) 0 := by
  have hX₀ : 0 < X :=
    hX ▸ mul_pos ((by norm_num only : (0 : ℝ) < 0.2699).trans_le hc) (sq_pos_of_pos hL)
  have hm := refined_mid_mirror_nonneg hn ho hu hprod hp hq hr hX₀ hS hpass
  have hd :=
    refined_mid_corr_deficit_zero hn ho hu hprod hp hq hr hX₀
      ((by norm_num only : (113 / 4 : ℝ) ≤ 28.251).trans hS) hpass
  have hk := refined_mid_conductor_edge_sharp hL hc (hX ▸ hS)
  dsimp only at hk hΓ
  rw [← hX] at hk
  have hmain := refined_mid_prime_upper_terms_sharp hGRH hn ho hu hprod hp hq hr hpass hF hpole
  dsimp only at hmain
  linarith only [hmain, hm, hd, hk, hΓ]

end PseudoPrime.PrimeTestBounds.MillerRabin
