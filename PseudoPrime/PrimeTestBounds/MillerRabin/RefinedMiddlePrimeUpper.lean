/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeSum
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleDirichlet
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalar
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalar
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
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

/-! # Signed upper bound with the middle-interval corrections retained -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The Gamma term at any logarithmic cutoff is the local term at the origin plus
the Gamma kernel integrated against the symmetric second difference of the translated spline. -/
theorem refined_mid_gamma_spatial {e S K : ℝ} (hK : 0 ≤ K)
    (hFourier : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤
      K / (1 / 4 + t ^ 2)) :
    let F := refinedSplineTranslatedKernel e
    let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S
    ((1 / (2 * Real.pi) : ℝ) • AnalyticNumberTheory.RiemannXi.zetaGammaPair
      (fun x ↦ (f x : ℂ)) (1 / 2)).re =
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
  simp only [hn, Nat.cast_mul, Real.log_mul hp hq, Real.log_mul hp hr,
    Real.log_mul hq hr, Real.log_mul (mul_ne_zero hp hq) hr]
  ring

/-- Under GRH and the all-pass hypothesis, compare the signed test to its correlation.
The certified numerical zero budget and the supplied pole bound leave a strict margin
of `153.846`. The conductor term, signed Gamma term, mirror sum and correlation deficit
are displayed separately at the actual cutoff. -/
theorem refined_mid_prime_upper_with_terms {n p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r)
    (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ}
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hF : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2))
    (hpole : (154.19 : ℝ) < 2 * (AnalyticNumberTheory.General.fourierLaplace
      (fun x ↦ (refinedSplineCorrelation x : ℂ))
      (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re) :
    let S := Real.log X
    let e : ℝ := 155 / 10 ^ 8
    let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S
    refinedMidPrimeSum hp hq hr X <
      2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 +
      (2 * Real.log n / 3) * refinedSplineTranslatedKernel e S +
      ((1 / (2 * Real.pi) : ℝ) • AnalyticNumberTheory.RiemannXi.zetaGammaPair
        (fun x ↦ (f x : ℂ)) (1 / 2)).re - refinedMidMirrorSum hp hq hr X +
      2 * refinedMidCorrDeficit hp hq hr - 153.846 := by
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
  have hsig := refined_signed_pair_with_origin hp hq hr hpq hpr hqr hGRH
    (e := e) (S := S) hK hF
    ⟨ha.2.2.2, ha.1, ha.2.1⟩ ⟨hb.2.2.2, hb.1, hb.2.1⟩ ⟨hc.2.2.2, hc.1, hc.2.1⟩
  have hcorr := refined_corr_ukt_formula hn ho hu hprod hp hq hr hGRH hK hF hpass
  have hzeta := refined_correlation_zeta_real hGRH.riemann hK hF
  have hzero := refined_correlation_zero_le_budget hGRH.riemann hF
  have hdef := refined_mid_corr_deficit_eq hp hq hr
  dsimp only at hcorr
  dsimp only [a, b, c, S, e] at za zb zc hsig
  rw [refined_mid_even_arithmetic hp hq hr X, log_pair_conductors hprod, refined_mid_test_origin]
    at hsig
  dsimp only
  linarith only [za, zb, zc, hsig, hcorr, hzeta, hzero, hdef, hpole]

/-- The upper-bound terms other than the pole, the correlation zeros and the trace deficit.
At cutoff `X` these are the conductor contribution, the signed Gamma term and the negative
of the mirror arithmetic sum. -/
noncomputable def refinedMidArchCorrection {p q r : ℕ} (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (n : ℕ) (X : ℝ) : ℝ :=
  let S := Real.log X
  let e : ℝ := 155 / 10 ^ 8
  let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S
  (2 * Real.log n / 3) * refinedSplineTranslatedKernel e S +
    ((1 / (2 * Real.pi) : ℝ) • AnalyticNumberTheory.RiemannXi.zetaGammaPair
      (fun x ↦ (f x : ℂ)) (1 / 2)).re - refinedMidMirrorSum hp hq hr X

private theorem mid_decay_weight_start :
    Real.exp ((66561 : ℝ) / 20480 - 13 / 8) ≤ 5.1 := by
  let x : ℝ := (66561 / 20480 - 13 / 8) / 2
  have hx : 0 ≤ x := by norm_num only [x]
  have h := mid_exp_upper (x := x) (u := 2.258)
    (by rw [abs_of_nonneg hx]; norm_num only [x]) (by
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
      have hd := div_le_div_of_nonneg_right (refined_decay_sample_exp_bound hi hmax)
        (by norm_num only : (0 : ℝ) ≤ 10 ^ 15)
      convert hd using 1
      dsimp only [v]
      ring
    have hti : (i : ℝ) ≤ 289280 := by exact_mod_cast hmax.le
    have ht : Real.exp t ≤ 3 ^ 13 := by
      calc
        _ ≤ Real.exp 13 := Real.exp_le_exp.mpr (by dsimp only [t]; linarith only [hti])
        _ = (Real.exp 1) ^ 13 := by rw [← Real.exp_natCast_mul]; norm_num only
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
    have hsum : v + t = b := by dsimp only [v, t, b]; ring
    calc
      _ ≤ ((304696347018533 / 10 ^ 15 : ℝ) * Real.exp v + 10241 / 10 ^ 15) * Real.exp t :=
        mul_le_mul_of_nonneg_right habs (Real.exp_nonneg _)
      _ = (304696347018533 / 10 ^ 15 : ℝ) * Real.exp b + (10241 / 10 ^ 15) * Real.exp t := by
        rw [add_mul, mul_assoc, ← Real.exp_add, hsum]
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_left mid_decay_weight_start
          (by norm_num only : (0 : ℝ) ≤ 304696347018533 / 10 ^ 15)
        have h₂ := mul_le_mul_of_nonneg_left ht
          (by norm_num only : (0 : ℝ) ≤ 10241 / 10 ^ 15)
        dsimp only [b]
        linarith only [h₁, h₂]
  · rw [refined_spline_end_zero]
    norm_num only [Int.cast_zero, zero_div, abs_zero, zero_mul]

private theorem mid_decay_vertex_near {i : ℕ} (hi : 66561 ≤ i) (hmax : i ≤ 289280)
    {u : ℝ} (hu : u / 2 ≤ (i : ℝ) / 20480 - 13 / 8 + 1 / 20480) :
    |(refinedSplineSample i : ℝ) / 10 ^ 15| * Real.exp (u / 2) ≤ 1.6 := by
  have he : Real.exp (1 / 20480 : ℝ) ≤ 1.01 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num only) (by norm_num only)).trans
      (by norm_num only)
  calc
    _ ≤ |(refinedSplineSample i : ℝ) / 10 ^ 15| *
        Real.exp ((i : ℝ) / 20480 - 13 / 8 + 1 / 20480) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) (abs_nonneg _)
    _ = (|(refinedSplineSample i : ℝ) / 10 ^ 15| *
        Real.exp ((i : ℝ) / 20480 - 13 / 8)) * Real.exp (1 / 20480) := by
      rw [Real.exp_add, mul_assoc]
    _ ≤ (1.56 : ℝ) * 1.01 := mul_le_mul (mid_decay_weighted_sample hi hmax) he
      (Real.exp_nonneg _) (by norm_num only)
    _ ≤ _ := by norm_num only

/-- On the rounded exponential part of the spline the weighted absolute height
is at most `1.6`. The sample estimate and linear interpolation include the rounding allowance. -/
theorem refined_mid_decay_weighted_le {u : ℝ} (hu : 3.2501 ≤ u) :
    |refinedSplineLinear u| * Real.exp (u / 2) ≤ 1.6 := by
  by_cases h25 : 25 ≤ u
  · rw [refined_spline_linear_zero (Or.inr h25), abs_zero, zero_mul]
    norm_num only
  let z : ℝ := 10240 * (u + 13 / 4)
  have hz₀ : 0 ≤ z := by dsimp only [z]; linarith only [hu]
  have hz₁ : z < 289280 := by dsimp only [z]; linarith only [lt_of_not_ge h25]
  let i := ⌊z⌋₊
  let t := z - i
  have hi : i < 289280 := (Nat.floor_lt hz₀).mpr hz₁
  have hstart : 66561 ≤ i := (Nat.le_floor_iff hz₀).mpr (by dsimp only [z]; linarith only [hu])
  have ht₀ : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hz₀)
  have ht₁ : t ≤ 1 := (sub_le_iff_le_add.mpr
    (by simpa only [add_comm] using (Nat.lt_floor_add_one z).le))
  have hcoord : ((i : ℝ) + t) / 10240 - 13 / 4 = u := by
    dsimp only [t, z]
    ring
  have hparam : u / 2 = ((i : ℝ) + t) / 20480 - 13 / 8 := by linarith only [hcoord]
  have ha := mid_decay_vertex_near hstart hi.le (u := u) (by linarith only [hparam, ht₁])
  have hb := mid_decay_vertex_near (hstart.trans (Nat.le_succ _)) hi (u := u) (by
    rw [Nat.cast_succ]
    linarith only [hparam, ht₁])
  have hcell := refined_spline_linear_cell hi ht₀ ht₁
  rw [hcoord] at hcell
  rw [hcell]
  let A : ℝ := (refinedSplineSample i : ℝ) / 10 ^ 15
  let B : ℝ := (refinedSplineSample (i + 1) : ℝ) / 10 ^ 15
  rw [show ((1 - t) * (refinedSplineSample i : ℝ) + t * (refinedSplineSample (i + 1) : ℝ)) /
    10 ^ 15 = (1 - t) * A + t * B by dsimp only [A, B]; ring]
  have h₀ := abs_add_le ((1 - t) * A) (t * B)
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht₁), abs_of_nonneg ht₀] at h₀
  calc
    _ ≤ ((1 - t) * |A| + t * |B|) * Real.exp (u / 2) :=
      mul_le_mul_of_nonneg_right h₀ (Real.exp_nonneg _)
    _ = (1 - t) * (|A| * Real.exp (u / 2)) + t * (|B| * Real.exp (u / 2)) := by ring
    _ ≤ (1 - t) * 1.6 + t * 1.6 :=
      add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left hb ht₀)
    _ = _ := by ring

/-- At correlation arguments at least `23`, the overlap lies in `[-13/4, 2]`
and the shifted factor lies in the exponential tail. A weighted absolute mass
at most `2.1` on the overlap gives the required correlation height `3.36`. -/
theorem refined_mid_corr_height_of_mass
    (hMass : (∫ v in Set.Icc (-(13 / 4) : ℝ) 2,
      |refinedSplineLinear v| * Real.exp (-v / 2)) ≤ 2.1)
    {u : ℝ} (hu : 23 ≤ u) : Real.exp (u / 2) * |refinedSplineCorrelation u| ≤ 3.36 := by
  let I : Set ℝ := Set.Icc (-(13 / 4)) 2
  let f (v : ℝ) := Real.exp (u / 2) * (refinedSplineLinear v * refinedSplineLinear (u + v))
  let w (v : ℝ) := |refinedSplineLinear v| * Real.exp (-v / 2)
  have hzero (v : ℝ) (hv : v ∉ I) : f v = 0 := by
    have h : ¬ (-(13 / 4) : ℝ) ≤ v ∨ ¬ v ≤ 2 := not_and_or.mp hv
    rcases h with h | h
    · have hleft : refinedSplineLinear v = 0 :=
        refined_spline_linear_zero (Or.inl (by linarith only [lt_of_not_ge h]))
      simp only [f, hleft, zero_mul, mul_zero]
    · have hright : 25 ≤ u + v := by linarith only [hu, lt_of_not_ge h]
      simp only [f, refined_spline_linear_zero (Or.inr hright), mul_zero]
  have hρ : Real.exp (u / 2) * refinedSplineCorrelation u = ∫ v in I, f v := by
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      refinedSplineCorrelation]
    dsimp only [f]
    rw [← MeasureTheory.integral_neg_eq_self
      (fun v ↦ refinedSplineLinear (-v) * refinedSplineLinear (u - v)) MeasureTheory.volume,
      ← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall fun v ↦ by
      simp only [neg_neg, sub_neg_eq_add]
  have hw : Continuous w := continuous_refined_spline_linear.abs.mul
    (Real.continuous_exp.comp (continuous_neg.div_const 2))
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
          exact mul_le_mul_of_nonneg_left (refined_mid_decay_weighted_le htail)
            (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
    _ = 1.6 * ∫ v in I, w v := MeasureTheory.integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hMass (by norm_num only)).trans_eq (by norm_num only)

/-- The signed prime-sum upper bound used in the global witness proof follows from
the weighted absolute overlap mass and the two bounds on the
conductor, Gamma and mirror correction. Under RH the reciprocal Mangoldt interval
bound supplies the arithmetic factor for the trace deficit. -/
theorem refined_mid_prime_upper_of_arch {n p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r)
    (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 0 < X) (hS : 23 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hF : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2))
    (hpole : (154.19 : ℝ) < 2 * (AnalyticNumberTheory.General.fourierLaplace
      (fun x ↦ (refinedSplineCorrelation x : ℂ))
      (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re)
    (hMass : Real.log X < 28.25 → (∫ v in Set.Icc (-(13 / 4) : ℝ) 2,
      |refinedSplineLinear v| * Real.exp (-v / 2)) ≤ 2.1)
    (hArch : refinedMidArchCorrection hp hq hr n X ≤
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
    have hψ := AnalyticNumberTheory.Arithmetic.reciprocal_mangoldt_interval_error
      hGRH.riemann hX hXle hS (by rw [Real.log_exp]; norm_num only)
    rw [Real.log_exp] at hψ
    have hDef := refined_mid_corr_deficit_le hn ho hu hprod hp hq hr hX hpass
      (fun _ hu' ↦ refined_mid_corr_height_of_mass (hMass hcut) (hS.trans hu'.1.le))
    simp only [refinedMidSignedError, ite_eq_left hcut] at hArch ⊢
    linarith only [hmain, hDef, hArch, (abs_lt.mp hψ).2]
  · have hDef := refined_mid_corr_deficit_zero hn ho hu hprod hp hq hr hX
      (by linarith only [le_of_not_gt hcut]) hpass
    simp only [refinedMidSignedError, ite_eq_right hcut] at hArch ⊢
    linarith only [hmain, hDef, hArch]

private theorem refined_mid_kernel_weighted (u : ℝ) :
    |refinedSplineTranslatedKernel (155 / 10 ^ 8) u| ≤ 148 * Real.exp (-u / 2) := by
  let e : ℝ := 155 / 10 ^ 8
  have hf := refined_weighted_kernel_le (e := e) (u := u)
    (by norm_num only : (0 : ℝ) ≤ 2.2) (refined_spline_linear_weighted_le refined_weighted_sample)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hf
  have ht : Real.exp (e / 2) ≤ 1.01 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num only [e])
      (by norm_num only [e])).trans (by norm_num only [e])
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
      mul_le_mul (refined_mid_gamma_kernel_le hy) (refined_mid_kernel_weighted _)
        (abs_nonneg _) (mul_nonneg (by norm_num only) (Real.exp_nonneg _))
    _ = _ := by
      rw [show (2 * Real.exp (-y / 2)) * (148 * Real.exp (-(S - y) / 2)) =
        296 * (Real.exp (-y / 2) * Real.exp (-(S - y) / 2)) by ring, ← Real.exp_add]
      congr 2
      ring

private theorem refined_mid_gamma_tail_small {S : ℝ} (hS : 51 ≤ S) :
    |∫ y in Set.Ioi (0 : ℝ), refinedZetaGammaKernel y *
      refinedSplineTranslatedKernel (155 / 10 ^ 8) (S - y)| < 0.046 := by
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
  have hI : I ⊆ Set.Ioi 0 := by
    intro y hy
    have h := (Set.mem_Icc.mp hy).1
    change S - 50 - e ≤ y at h
    dsimp only [e] at h
    exact Set.mem_Ioi.mpr (by linarith only [h, hS])
  change |∫ y in Set.Ioi (0 : ℝ), f y| < _
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy ↦ hzero y (fun hyI ↦ hy (hI hyI))),
    ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← Real.norm_eq_abs]
  have hb := MeasureTheory.norm_setIntegral_le_of_norm_le_const
    (s := I) (μ := MeasureTheory.volume) (f := f) isCompact_Icc.measure_lt_top
    (fun y hy ↦ by
      have hy' := (Set.mem_Icc.mp hy).1
      change S - 50 - e ≤ y at hy'
      dsimp only [e] at hy'
      rw [Real.norm_eq_abs]
      exact refined_mid_gamma_band (by linarith only [hy', hS]))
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

/-- At logarithmic cutoffs at least 51 the signed prime sum satisfies the upper
bound of the global comparison. The conductor and mirror terms vanish, and
the weighted kernel bound makes the remaining Gamma correction smaller than
the margin between the certified pole and zero bounds. -/
theorem refined_mid_prime_upper_log51 {n p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r)
    (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 0 < X) (hS : 51 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hF : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2))
    (hpole : (154.19 : ℝ) < 2 * (AnalyticNumberTheory.General.fourierLaplace
      (fun x ↦ (refinedSplineCorrelation x : ℂ))
      (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re) :
    refinedMidPrimeSum hp hq hr X ≤
      2 * (∫ u : ℝ, refinedSplineLinear u ^ 2) * Real.log n / 3 +
        refinedMidSignedError (Real.log X) := by
  apply refined_mid_prime_upper_of_arch hGRH hn ho hu hprod hp hq hr hX
    ((by norm_num only : (23 : ℝ) ≤ 51).trans hS) hpass hF hpole
  · intro hcut
    exact False.elim (by linarith only [hcut, hS])
  have hS₀ : 50 + 155 / 10 ^ 8 ≤ Real.log X := by linarith only [hS]
  have hkernel : refinedSplineTranslatedKernel (155 / 10 ^ 8) (Real.log X) = 0 :=
    refined_spline_translated_kernel_zero (Or.inr (by linarith only [hS₀]))
  dsimp only [refinedMidArchCorrection]
  rw [hkernel, mul_zero, zero_add, refined_mid_mirror_zero hp hq hr hS₀, sub_zero,
    refined_signed_gamma_pair_spatial hS₀ (by norm_num only) hF]
  have hγ := (abs_lt.mp (refined_mid_gamma_tail_small hS)).1
  rw [ite_eq_right (by linarith only [hS]), max_eq_right (by linarith only [hS]),
    mul_zero, add_zero]
  linarith only [hγ]

end PseudoPrime.PrimeTestBounds.MillerRabin
