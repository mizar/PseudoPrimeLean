/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier

/-! # Arithmetic terms of the middle-interval signed spline test -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The signed prime-power sum of the three pair characters at cutoff `X`, evaluated
over the support of the fixed translated kernel. -/
noncomputable def refinedMidPrimeSum {p q r : ℕ} (hp : Odd p) (hq : Odd q) (hr : Odd r) (X : ℝ) :
    ℝ :=
  ∑ m ∈ Finset.Ioc 0 ⌊Real.exp (Real.log X + 13 / 2 - 155 / 10 ^ 8)⌋₊,
    (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
      (splinePairTrace hp hq hr m *
        refinedSplineTranslatedKernel (155 / 10 ^ 8) (Real.log X - Real.log m))

/-- The second arithmetic term of the even test, with the logarithmic argument
added to the cutoff. Its finite range follows from the right support endpoint. -/
noncomputable def refinedMidMirrorSum {p q r : ℕ} (hp : Odd p) (hq : Odd q) (hr : Odd r) (X : ℝ) :
    ℝ :=
  ∑ m ∈ Finset.Ioc 0 ⌊Real.exp (50 + 155 / 10 ^ 8 - Real.log X)⌋₊,
    (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
      (splinePairTrace hp hq hr m *
        refinedSplineTranslatedKernel (155 / 10 ^ 8) (Real.log X + Real.log m))

/-- The signed correlation sum minus its zeta counterpart is the negative of this
weighted trace deficit. The contribution comes from prime powers above the cutoff
when every prime through the cutoff passes. -/
noncomputable def refinedMidCorrDeficit {p q r : ℕ} (hp : Odd p) (hq : Odd q) (hr : Odd r) : ℝ :=
  ∑' m : ℕ,
    (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
      ((1 - splinePairTrace hp hq hr m) * refinedSplineCorrelation (Real.log m))

/-- A bounded logarithmic support makes a Mangoldt-weighted term finitely supported,
even in the presence of an arbitrary multiplicative weight. -/
private theorem weighted_log_support (a : ℕ → ℝ) {f : ℝ → ℝ} {R : ℝ} (hR : ∀ y, R < y → f y = 0) :
    ∀ m ∉ Finset.Ioc 0 ⌊Real.exp R⌋₊,
      (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * (a m * f (Real.log m)) = 0 := by
  intro m hm
  by_cases hz : m = 0
  · simp only [hz, Nat.cast_zero, Real.sqrt_zero, div_zero, zero_mul]
  · have hgt : ⌊Real.exp R⌋₊ < m :=
      lt_of_not_ge (fun hle ↦ hm (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hz, hle⟩))
    have hl :=
      (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))).mpr
        ((Nat.floor_lt' hz).mp hgt)
    rw [hR _ hl, mul_zero, mul_zero]

/-- At the origin the two halves of the signed test agree with the kernel at the cutoff. -/
theorem refined_mid_test_origin (e S : ℝ) :
    splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S 0 =
      refinedSplineTranslatedKernel e S := by
  rw [splineSignedTest, add_zero, sub_zero, refined_shifted_self_convolution]
  ring

/-- Doubling the arithmetic term of the signed even test gives the sum of the
forward and mirror prime-power sums, including when the mirror term is nonzero. -/
theorem refined_mid_even_arithmetic {p q r : ℕ} (hp : Odd p) (hq : Odd q) (hr : Odd r) (X : ℝ) :
    2 *
        (∑' m : ℕ,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            (splinePairTrace hp hq hr m *
              splineSignedTest (fun u ↦ refinedSplineLinear (u - (155 / 10 ^ 8) / 2)) (Real.log X)
                (Real.log m))) =
      refinedMidPrimeSum hp hq hr X + refinedMidMirrorSum hp hq hr X := by
  let e : ℝ := 155 / 10 ^ 8
  let S := Real.log X
  let a := splinePairTrace hp hq hr
  let w (m : ℕ) := (ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ)
  let main (m : ℕ) := w m * (a m * refinedSplineTranslatedKernel e (S - Real.log m))
  let mirror (m : ℕ) := w m * (a m * refinedSplineTranslatedKernel e (S + Real.log m))
  have hmain :=
    weighted_log_support a (f := fun y ↦ refinedSplineTranslatedKernel e (S - y)) (R :=
      S + 13 / 2 - e)
      (fun _ hy ↦ refined_spline_translated_kernel_zero (Or.inl (by linarith only [hy])))
  have hmirror :=
    weighted_log_support a (f := fun y ↦ refinedSplineTranslatedKernel e (S + y)) (R := 50 + e - S)
      (fun _ hy ↦ refined_spline_translated_kernel_zero (Or.inr (by linarith only [hy])))
  have hm : Summable main := summable_of_ne_finset_zero hmain
  have hr' : Summable mirror := summable_of_ne_finset_zero hmirror
  rw [← tsum_mul_left]
  calc
    _ = ∑' m : ℕ, (main m + mirror m) := by
      apply tsum_congr
      intro m
      rw [splineSignedTest, refined_shifted_self_convolution, refined_shifted_self_convolution]
      dsimp only [main, mirror, S, e, w, a]
      ring
    _ = _ := by
      rw [hm.tsum_add hr', tsum_eq_sum hmain, tsum_eq_sum hmirror]
      rfl

/-- The correlation sum for the pair characters and the trace deficit together
give the zeta correlation sum. The common support proves summability. -/
theorem refined_mid_corr_deficit_eq {p q r : ℕ} (hp : Odd p) (hq : Odd q) (hr : Odd r) :
    (∑' m : ℕ,
          (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
            (splinePairTrace hp hq hr m * refinedSplineCorrelation (Real.log m))) +
        refinedMidCorrDeficit hp hq hr =
      ∑' m : ℕ,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          refinedSplineCorrelation (Real.log m) := by
  have hs (a : ℕ → ℝ) :
    Summable
      (fun m : ℕ ↦
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          (a m * refinedSplineCorrelation (Real.log m))) :=
    summable_of_ne_finset_zero
      (weighted_log_support a (R := 113 / 4)
        (fun y hy ↦ refined_spline_correlation_zero (hy.le.trans (le_abs_self y))))
  unfold refinedMidCorrDeficit
  rw [← (hs _).tsum_add (hs _)]
  apply tsum_congr
  intro m
  ring

/-- The mirror sum vanishes when the logarithmic cutoff is at or beyond the
translated kernel's right support endpoint. -/
theorem refined_mid_mirror_zero {p q r : ℕ} (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ}
    (hS : 50 + 155 / 10 ^ 8 ≤ Real.log X) : refinedMidMirrorSum hp hq hr X = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  have hmpos := (Finset.mem_Ioc.mp hm).1
  have hlog := Real.log_nonneg (Nat.one_le_cast.mpr hmpos)
  rw [refined_spline_translated_kernel_zero (Or.inr (by linarith only [hS, hlog])), mul_zero,
    mul_zero]

/-- With all prime bases passing, the deficit is zero as soon as the tested
cutoff includes the support of the correlation. -/
theorem refined_mid_corr_deficit_zero {n p q r : ℕ} [NeZero n] [NeZero p] [NeZero q] [NeZero r]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 0 < X) (hS : 113 / 4 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    refinedMidCorrDeficit hp hq hr = 0 := by
  simpa only [refinedMidCorrDeficit, refinedSplineCorrelation, mul_assoc] using
    refined_correlation_prime_correction_zero hn ho hu hprod hp hq hr hX hS hpass

private theorem refined_mid_deficit_support {n p q r : ℕ} [NeZero n] [NeZero p] [NeZero q]
    [NeZero r] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)]
    [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r)
    (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 0 < X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    refinedMidCorrDeficit hp hq hr =
      ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊Real.exp (113 / 4)⌋₊,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          ((1 - splinePairTrace hp hq hr m) * refinedSplineCorrelation (Real.log m)) := by
  apply tsum_eq_sum
  intro m hm
  by_cases hz : m = 0
  · simp only [hz, Nat.cast_zero, Real.sqrt_zero, div_zero, zero_mul]
  rcases le_or_gt m ⌊X⌋₊ with hle | hgt
  · rw [spline_pair_trace_one hn ho hu hprod hp hq hr hpass (Nat.pos_of_ne_zero hz)
        ((Nat.le_floor_iff hX.le).mp hle),
      sub_self, zero_mul, mul_zero]
  have hout : ⌊Real.exp (113 / 4)⌋₊ < m := lt_of_not_ge (fun h ↦ hm (Finset.mem_Ioc.mpr ⟨hgt, h⟩))
  have hl :=
    (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))).mpr
      ((Nat.floor_lt' hz).mp hout)
  have hzero : refinedSplineCorrelation (Real.log m) = 0 :=
    refined_spline_correlation_zero (hl.le.trans (le_abs_self _))
  rw [hzero, mul_zero, mul_zero]

/-- A pointwise bound for the weighted correlation height on the uncovered
logarithmic interval bounds the deficit by a weighted reciprocal Mangoldt sum. -/
theorem refined_mid_corr_deficit_weighted {n p q r : ℕ} [NeZero n] [NeZero p] [NeZero q] [NeZero r]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 0 < X) {height : ℝ → ℝ}
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hheight :
      ∀ u ∈ Set.Ioc (Real.log X) (113 / 4),
        Real.exp (u / 2) * |refinedSplineCorrelation u| ≤ height u) :
    refinedMidCorrDeficit hp hq hr ≤
      ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊Real.exp (113 / 4)⌋₊,
        (4 / 3 * height (Real.log m)) * (ArithmeticFunction.vonMangoldt m / (m : ℝ)) := by
  rw [refined_mid_deficit_support hn ho hu hprod hp hq hr hX hpass]
  apply Finset.sum_le_sum
  intro m hm
  obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ioc.mp hm
  have hm₀ : 0 < m := (Nat.zero_le _).trans_lt hmlo
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm₀
  have hu₁ := Real.log_lt_log hX ((Nat.floor_lt' hm₀.ne').mp hmlo)
  have hu₂ := Real.log_le_log hmpos ((Nat.le_floor_iff (Real.exp_nonneg _)).mp hmhi)
  rw [Real.log_exp] at hu₂
  have hrho := hheight (Real.log m) ⟨hu₁, hu₂⟩
  have hroot : Real.exp (Real.log m / 2) = Real.sqrt m := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hmpos, div_eq_mul_one_div]
  rw [hroot, mul_comm] at hrho
  have hρ : |refinedSplineCorrelation (Real.log m)| ≤ height (Real.log m) / Real.sqrt m :=
    (le_div_iff₀ (Real.sqrt_pos.mpr hmpos)).mpr hrho
  obtain ⟨hlo, hhi⟩ := spline_pair_trace_bounds hp hq hr m
  have hA := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hρ) (sub_nonneg.mpr hhi)
  have hB :=
    mul_le_mul_of_nonneg_right (show 1 - splinePairTrace hp hq hr m ≤ 4 / 3 by linarith only [hlo])
      ((abs_nonneg _).trans hρ)
  calc
    _ ≤
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          ((4 / 3) * (height (Real.log m) / Real.sqrt m)) :=
      mul_le_mul_of_nonneg_left (hA.trans hB)
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
    _ =
        (4 / 3 * height (Real.log m) * ArithmeticFunction.vonMangoldt m) /
          (Real.sqrt m * Real.sqrt m) :=
      by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [Real.mul_self_sqrt hmpos.le, mul_div_assoc]

/-- A constant weighted height bound of 3.36 gives the existing deficit
bound with coefficient 4.48 on the reciprocal Mangoldt sum. -/
theorem refined_mid_corr_deficit_le {n p q r : ℕ} [NeZero n] [NeZero p] [NeZero q] [NeZero r]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 0 < X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hheight :
      ∀ u ∈ Set.Ioc (Real.log X) (113 / 4),
        Real.exp (u / 2) * |refinedSplineCorrelation u| ≤ 3.36) :
    refinedMidCorrDeficit hp hq hr ≤
      4.48 *
        ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊Real.exp (113 / 4)⌋₊,
          ArithmeticFunction.vonMangoldt m / (m : ℝ) := by
  rw [Finset.mul_sum, show (4.48 : ℝ) = 4 / 3 * 3.36 by norm_num only]
  exact refined_mid_corr_deficit_weighted hn ho hu hprod hp hq hr hX hpass hheight

end PseudoPrime.PrimeTestBounds.MillerRabin
