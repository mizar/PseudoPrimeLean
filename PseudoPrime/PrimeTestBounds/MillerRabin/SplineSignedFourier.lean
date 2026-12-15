/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.AngularConvolutionTests
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNorm
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
public import PseudoPrime.AnalyticNumberTheory.General.FourierExplicitWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Fourier bounds for the signed spline test -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The autocorrelation of the Appendix A spline has support in
`[-113/4, 113/4]`, because the original spline has support in
`[-13/4, 25]`. This support is unchanged by translating the spline. -/
theorem refined_spline_correlation_zero {x : ℝ} (hx : 113 / 4 ≤ |x|) :
    (∫ y, refinedSplineLinear (-y) * refinedSplineLinear (x - y)) = 0 := by
  have h : (fun y ↦ refinedSplineLinear (-y) * refinedSplineLinear (x - y)) = fun _ : ℝ ↦ 0 := by
    funext y
    rcases le_total 0 x with hx₀ | hx₀
    · rw [abs_of_nonneg hx₀] at hx
      by_cases hy : -y ≤ -13 / 4
      · rw [refined_spline_linear_zero (Or.inl hy), zero_mul]
      · rw [refined_spline_linear_zero (u := x - y)
            (Or.inr (by linarith only [hx, lt_of_not_ge hy])),
          mul_zero]
    · rw [abs_of_nonpos hx₀] at hx
      by_cases hy : 25 ≤ -y
      · rw [refined_spline_linear_zero (Or.inr hy), zero_mul]
      · rw [refined_spline_linear_zero (u := x - y)
            (Or.inl (by linarith only [hx, lt_of_not_ge hy])),
          mul_zero]
  rw [h, MeasureTheory.integral_zero]

/-- The autocorrelation used in the even logarithmic test. -/
noncomputable def refinedSplineCorrelation (u : ℝ) : ℝ :=
  ∫ y, refinedSplineLinear (-y) * refinedSplineLinear (u - y)

/-- The original spline has compact support on its grid interval. -/
private theorem refined_spline_compact : HasCompactSupport refinedSplineLinear := by
  apply HasCompactSupport.intro (K := Set.Icc (-13 / 4 : ℝ) 25) isCompact_Icc
  intro u hu
  exact
    refined_spline_linear_zero
      (by
        by_contra! h
        exact hu ⟨h.1.le, h.2.le⟩)

/-- The translated spline is integrable since its unshifted version is
continuous and compactly supported. -/
private theorem refined_shifted_spline_integrable (e : ℝ) :
    MeasureTheory.Integrable (fun u ↦ refinedSplineLinear (u - e / 2)) := by
  have hf : MeasureTheory.Integrable refinedSplineLinear :=
    continuous_refined_spline_linear.integrable_of_hasCompactSupport refined_spline_compact
  have hmap :=
    (MeasureTheory.measurePreserving_add_right (MeasureTheory.volume : MeasureTheory.Measure ℝ)
          (-(e / 2))).integrable_comp_of_integrable
      hf
  simpa only [Function.comp_def, sub_eq_add_neg] using hmap

/-- Translating both copies of the spline leaves the autocorrelation
unchanged. -/
private theorem refined_shifted_correlation_eq (e : ℝ) :
    (fun u ↦ ∫ y, refinedSplineLinear (-y - e / 2) * refinedSplineLinear (u - y - e / 2)) =
      refinedSplineCorrelation := by
  funext u
  unfold refinedSplineCorrelation
  rw [←
    MeasureTheory.integral_add_right_eq_self
      (fun y ↦ refinedSplineLinear (-y) * refinedSplineLinear (u - y)) (e / 2)]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  rw [show -y - e / 2 = -(y + e / 2) by ring, show u - y - e / 2 = u - (y + e / 2) by ring]

/-- The exponential moment of the autocorrelation factors as the product
of the two opposite exponential moments of the spline. This includes the
half-frequency pole term of the zeta explicit formula. -/
theorem refined_correlation_exp_moment (s : ℝ) :
    (∫ u, Real.exp (s * u) * refinedSplineCorrelation u) =
      (∫ u, Real.exp (-s * u) * refinedSplineLinear u) *
        ∫ u, Real.exp (s * u) * refinedSplineLinear u := by
  let F (u : ℝ) := Real.exp (-s * u) * refinedSplineLinear u
  let G (u : ℝ) := Real.exp (s * u) * refinedSplineLinear u
  have hF : MeasureTheory.Integrable F := by
    have hcont : Continuous F :=
      (by fun_prop : Continuous (fun u : ℝ ↦ Real.exp (-s * u))).mul
        continuous_refined_spline_linear
    exact hcont.integrable_of_hasCompactSupport refined_spline_compact.mul_left
  have hG : MeasureTheory.Integrable G := by
    have hcont : Continuous G :=
      (by fun_prop : Continuous (fun u : ℝ ↦ Real.exp (s * u))).mul continuous_refined_spline_linear
    exact hcont.integrable_of_hasCompactSupport refined_spline_compact.mul_left
  have hFn : MeasureTheory.Integrable (fun u ↦ F (-u)) :=
    (MeasureTheory.Measure.measurePreserving_neg
          (MeasureTheory.volume : MeasureTheory.Measure ℝ)).integrable_comp_of_integrable
      hF
  have h := MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ) hFn hG
  change (∫ u, ∫ v, F (-v) * G (u - v)) = (∫ v, F (-v)) * ∫ v, G v at h
  rw [MeasureTheory.integral_neg_eq_self F MeasureTheory.volume] at h
  refine (MeasureTheory.integral_congr_ae ?_).trans h
  filter_upwards with u
  rw [refinedSplineCorrelation, ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with v
  dsimp only [F, G]
  rw [← mul_mul_mul_comm, ← Real.exp_add, show -s * -v + s * (u - v) = s * u by ring]

/-- At the zeta pole frequency the autocorrelation transform is the
product of the spline's two half-exponential moments. -/
theorem refined_correlation_fourier_pole :
    AnalyticNumberTheory.General.fourierLaplace (fun u ↦ (refinedSplineCorrelation u : ℂ))
        (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ)) =
      (((∫ u, Real.exp (-(1 / 2 : ℝ) * u) * refinedSplineLinear u) *
            ∫ u, Real.exp ((1 / 2 : ℝ) * u) * refinedSplineLinear u :
          ℝ) :
        ℂ) := by
  have hscale : 2 * Real.pi * (1 / (4 * Real.pi)) = (1 / 2 : ℝ) := by
    rw [← mul_div_assoc, mul_one, mul_div_mul_right _ _ Real.pi_ne_zero]
    norm_num only
  rw [← refined_correlation_exp_moment (1 / 2)]
  simp only [AnalyticNumberTheory.General.fourierLaplace_eq_weighted_fourier, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add,
    Complex.mul_re, sub_zero, hscale, Real.fourier_real_eq_integral_exp_smul, mul_zero,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, Complex.real_smul,
    ← Complex.ofReal_mul, integral_complex_ofReal]

/-- For a passing uniform Korselt triple, the prime-power sum in the
autocorrelation correction vanishes at every cutoff with log at least
`113/4`. Each integer either lies in the tested range or outside the
autocorrelation support. -/
theorem refined_correlation_prime_correction_zero {n p q r : ℕ} [NeZero n] [NeZero p] [NeZero q]
    [NeZero r] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)]
    [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r)
    (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ} (hpos : 0 < X) (hX : 113 / 4 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    (∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * (1 - splinePairTrace hp hq hr m) *
          (∫ y, refinedSplineLinear (-y) * refinedSplineLinear (Real.log m - y))) =
      0 := by
  calc
    _ = ∑' _ : ℕ, (0 : ℝ) := by
      apply tsum_congr
      intro m
      by_cases hm : m = 0
      · simp only [hm, Nat.cast_zero, Real.sqrt_zero, div_zero, zero_mul]
      by_cases hle : (m : ℝ) ≤ X
      · rw [spline_pair_trace_one hn ho hu hprod hp hq hr hpass (Nat.pos_of_ne_zero hm) hle,
          sub_self, mul_zero, zero_mul]
      · have hl := Real.log_le_log hpos (le_of_not_ge hle)
        have ha := (hX.trans hl).trans (le_abs_self (Real.log (m : ℝ)))
        rw [refined_spline_correlation_zero ha, mul_zero]
    _ = 0 := tsum_zero

/-- Translating both convolution factors by half the shift translates
the convolution by the full shift. -/
private theorem refined_shifted_self_convolution (e u : ℝ) :
    (∫ v, refinedSplineLinear (v - e / 2) * refinedSplineLinear (u - v - e / 2)) =
      refinedSplineTranslatedKernel e u := by
  unfold refinedSplineTranslatedKernel
  rw [←
    MeasureTheory.integral_add_right_eq_self
      (fun v ↦ refinedSplineLinear v * refinedSplineLinear (u - e - v)) (-(e / 2))]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with v
  rw [sub_eq_add_neg (v : ℝ), show u - v - e / 2 = u - e - (v + -(e / 2)) by ring]

/-- At logarithmic cutoffs beyond the translated convolution's right
endpoint, the reflected term in the even test vanishes for every
nonnegative logarithmic argument. -/
theorem refined_signed_test_eq_half {e S y : ℝ} (hS : 50 + e ≤ S) (hy : 0 ≤ y) :
    splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S y =
      refinedSplineTranslatedKernel e (S - y) / 2 := by
  rw [splineSignedTest, refined_shifted_self_convolution, refined_shifted_self_convolution,
    refined_spline_translated_kernel_zero (u := S + y) (Or.inr (by linarith only [hS, hy])),
    zero_add]

/-- The conductor term of the signed explicit formula vanishes when
the logarithmic cutoff lies beyond the right endpoint of the kernel. -/
theorem refined_signed_test_at_zero {e S : ℝ} (hS : 50 + e ≤ S) :
    splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S 0 = 0 := by
  rw [refined_signed_test_eq_half hS le_rfl, sub_zero,
    refined_spline_translated_kernel_zero (Or.inr (by linarith only [hS])), zero_div]

/-- At these cutoffs, the signed even test is compactly supported
inside the logarithmic radius of the finite prime sum. -/
theorem refined_signed_test_compact {e S : ℝ} (hS : 50 + e ≤ S) :
    HasCompactSupport (splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S) := by
  let R := S + 13 / 2 - e
  apply HasCompactSupport.intro (K := Set.Icc (-R) R) isCompact_Icc
  intro y hy
  have habs : R < |y| := lt_of_not_ge fun h ↦ hy (abs_le.mp h)
  have hneg :=
    refined_spline_translated_kernel_zero (u := S - |y|) (e := e)
      (Or.inl
        (by
          dsimp only [R] at habs; linarith only [habs]))
  have heven := spline_signed_test_even (fun u ↦ refinedSplineLinear (u - e / 2)) S
  rcases le_total 0 y with h | h
  · rw [refined_signed_test_eq_half hS h, ← abs_of_nonneg h, hneg, zero_div]
  · rw [← heven y, refined_signed_test_eq_half hS (neg_nonneg.mpr h), ← abs_of_nonpos h, hneg,
      zero_div]

/-- The signed prime-power sum terminates at the last integer whose
logarithm lies in the translated convolution's support. -/
theorem refined_signed_tsum_eq_sum {p q r : ℕ} (hp : Odd p) (hq : Odd q) (hr : Odd r) (e S : ℝ) :
    (∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          (splinePairTrace hp hq hr m * refinedSplineTranslatedKernel e (S - Real.log m))) =
      ∑ m ∈ Finset.Ioc 0 ⌊Real.exp (S + 13 / 2 - e)⌋₊,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          (splinePairTrace hp hq hr m * refinedSplineTranslatedKernel e (S - Real.log m)) := by
  apply tsum_eq_sum
  intro m hm
  by_cases hz : m = 0
  · simp only [hz, Nat.cast_zero, Real.sqrt_zero, div_zero, zero_mul]
  · have hm₀ := Nat.pos_of_ne_zero hz
    have hgt : ⌊Real.exp (S + 13 / 2 - e)⌋₊ < m :=
      lt_of_not_ge (fun hle ↦ hm (Finset.mem_Ioc.mpr ⟨hm₀, hle⟩))
    have hl := (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hm₀)).mpr ((Nat.floor_lt' hz).mp hgt)
    rw [refined_spline_translated_kernel_zero (Or.inl (by linarith only [hl])), mul_zero, mul_zero]

/-- The prime-power term of the even test is half the signed sum at
cutoffs beyond the support. At zero the Mangoldt weight vanishes. -/
theorem refined_signed_prime_sum_eq {p q r : ℕ} (hp : Odd p) (hq : Odd q) (hr : Odd r) {e S : ℝ}
    (hS : 50 + e ≤ S) :
    (∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          (splinePairTrace hp hq hr m *
            splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S (Real.log m))) =
      (∑ m ∈ Finset.Ioc 0 ⌊Real.exp (S + 13 / 2 - e)⌋₊,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            (splinePairTrace hp hq hr m * refinedSplineTranslatedKernel e (S - Real.log m))) /
        2 := by
  rw [← refined_signed_tsum_eq_sum hp hq hr e S, ← tsum_div_const]
  apply tsum_congr
  intro m
  by_cases hm : m = 0
  · simp only [hm, Nat.cast_zero, Real.sqrt_zero, div_zero, zero_mul, zero_div]
  · have hy : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm))
    rw [refined_signed_test_eq_half hS hy]
    ring

/-- The real Fourier identities for the two spline tests and zeta imply
the signed upper bound once the signed gamma term and zeta zero sum
fit within the zeta pole term. The shared correlation gamma term cancels.
The zero weights include any multiplicities and the character average. -/
theorem refined_signed_upper_of_identities {ι : Type*} (γ : ι → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {n p q r : ℕ} [NeZero n] [NeZero p] [NeZero q] [NeZero r] [Fact p.Prime] [Fact q.Prime]
    [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {X e : ℝ} (hX : 0 < X) (hS : 50 + e ≤ Real.log X) (hcut : 113 / 4 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (G G₀ Zζ : ℝ) :
    let S := Real.log X
    let f (u : ℝ) := refinedSplineLinear (u - e / 2)
    let N := ∫ u, refinedSplineLinear u ^ 2
    let Z := ∑' i, w i * (splineAngularFourier (splineSignedTest f S) (γ i)).re
    let Z₀ := ∑' i, w i * (splineAngularFourier refinedSplineCorrelation (γ i)).re
    let P₀ :=
      ∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          (splinePairTrace hp hq hr m * refinedSplineCorrelation (Real.log m))
    let Pζ :=
      ∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * refinedSplineCorrelation (Real.log m)
    let pole :=
      2 *
        (AnalyticNumberTheory.General.fourierLaplace (fun u ↦ (refinedSplineCorrelation u : ℂ))
            (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re
    Summable (fun i ↦ w i * ‖splineAngularFourier f (γ i)‖ ^ 2) →
      2 *
          (∑' m : ℕ,
            (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
              (splinePairTrace hp hq hr m * splineSignedTest f S (Real.log m))) =
        G - Z →
      2 * P₀ = 2 * N * Real.log n / 3 + G₀ - Z₀ →
      2 * Pζ = pole + G₀ - Zζ →
      G + Zζ ≤ pole →
      (∑ m ∈ Finset.Ioc 0 ⌊Real.exp (S + 13 / 2 - e)⌋₊,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            (splinePairTrace hp hq hr m * refinedSplineTranslatedKernel e (S - Real.log m))) ≤
        2 * N * Real.log n / 3 := by
  intro S f N Z Z₀ P₀ Pζ pole hm hsign hchar hzeta hbudget
  have hzero : -Z ≤ Z₀ := by
    have h := spline_weighted_test_zero_sum_le γ w hw (refined_shifted_spline_integrable e) S hm
    change
      -Z ≤
        ∑' i,
          w i *
            (splineAngularFourier
                (fun u ↦
                  ∫ y, refinedSplineLinear (-y - e / 2) * refinedSplineLinear (u - y - e / 2))
                (γ i)).re at h
    rwa [refined_shifted_correlation_eq] at h
  have hcancel : P₀ = Pζ := by
    apply tsum_congr
    intro m
    by_cases hm : m = 0
    · simp only [hm, Nat.cast_zero, Real.sqrt_zero, div_zero, zero_mul]
    · by_cases hle : (m : ℝ) ≤ X
      · rw [spline_pair_trace_one hn ho hu hprod hp hq hr hpass (Nat.pos_of_ne_zero hm) hle,
          one_mul]
      · have hl := Real.log_le_log hX (le_of_not_ge hle)
        have ha := (hcut.trans hl).trans (le_abs_self (Real.log (m : ℝ)))
        rw [refinedSplineCorrelation, refined_spline_correlation_zero ha, mul_zero, mul_zero]
  rw [refined_signed_prime_sum_eq hp hq hr hS] at hsign
  linarith only [hzero, hcancel, hsign, hchar, hzeta, hbudget]

end PseudoPrime.PrimeTestBounds.MillerRabin
