/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Root
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PseudoPrime.Analysis.LogarithmicPowerAbsorption
public import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Log
import PseudoPrime.AnalyticNumberTheory.Arithmetic.SquarefreeReciprocalSums
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ElementaryOmegaTail
import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev

/-! # Truncated Möbius weights for the Barban–Vehov mean square -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- The unnormalised logarithmic Möbius weight at cutoff `V`. Its support
lies below `V`, and the logarithm is evaluated at `V/d` on that support. -/
noncomputable def logMobiusWeight (V d : ℕ) : ℝ :=
  if d ≤ V then (ArithmeticFunction.moebius d : ℝ) * Real.log ((V : ℝ) / d) else 0

/-- The difference of two logarithmic Möbius weights at cutoffs `U,V`.
Its divisor sum is the numerator of the Barban–Vehov sieve weight. -/
noncomputable def grahamWeight (U V d : ℕ) : ℝ :=
  logMobiusWeight V d - logMobiusWeight U d

/-- Below positive ordered cutoffs, the difference of the logarithmic
weights is the Möbius value times the common logarithmic interval length. -/
theorem grahamWeight_of_le {U V d : ℕ} (hd : 0 < d) (hdU : d ≤ U) (hUV : U ≤ V) :
    grahamWeight U V d = (ArithmeticFunction.moebius d : ℝ) * Real.log ((V : ℝ) / U) := by
  have hd₀ : (d : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hd)
  have hU : (U : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hd.trans_le hdU))
  have hV : (V : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hd.trans_le (hdU.trans hUV)))
  rw [grahamWeight, logMobiusWeight, logMobiusWeight, ite_eq_left (hdU.trans hUV), ite_eq_left hdU,
    Real.log_div hV hd₀, Real.log_div hU hd₀, Real.log_div hV hU]
  ring

/-- The real Möbius divisor sum is the convolution identity at the
given integer. This supplies the cancellation in the cutoff sums. -/
private theorem sum_moebius_divisor_real (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = (1 : ArithmeticFunction ℝ) n := by
  have h :=
    congrArg (fun f : ArithmeticFunction ℝ ↦ f n)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply] using h

/-- The divisor sum of the two-cutoff weight vanishes on integers
`1 < n ≤ U`. Möbius inversion cancels the common logarithmic factor. -/
theorem sum_grahamWeight_eq_zero {U V n : ℕ} (hn : 1 < n) (hnU : n ≤ U) (hUV : U ≤ V) :
    ∑ d ∈ n.divisors, grahamWeight U V d = 0 := by
  have hn₀ : 0 < n := zero_lt_one.trans hn
  have hz := sum_moebius_divisor_real n
  rw [ArithmeticFunction.one_apply_ne hn.ne'] at hz
  calc
    _ = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log ((V : ℝ) / U) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact
        grahamWeight_of_le (Nat.pos_of_mem_divisors hd)
          ((Nat.le_of_dvd hn₀ (Nat.dvd_of_mem_divisors hd)).trans hnU) hUV
    _ = 0 := by rw [← Finset.sum_mul, hz, zero_mul]

/-- Expand a bilinear sum of truncated divisor weights into an exact
least-common-multiple sum. A pair of divisors contributes on precisely
the multiples of its least common multiple, counted by natural division. -/
theorem divisor_weight_bilinear (X : ℕ) (D E : Finset ℕ) (f g : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc 0 X,
        (∑ d ∈ D.filter (fun d ↦ d ∣ n), f d) * ∑ e ∈ E.filter (fun e ↦ e ∣ n), g e) =
      ∑ d ∈ D, ∑ e ∈ E, ((X / (Nat.lcm d e) : ℕ) : ℝ) * (f d * g e) := by
  have h (d e : ℕ) :
    (∑ n ∈ Finset.Ioc 0 X, (if d ∣ n then f d else 0) * (if e ∣ n then g e else 0)) =
      ((X / (Nat.lcm d e) : ℕ) : ℝ) * (f d * g e) := by
    have he (n : ℕ) :
      (if d ∣ n then f d else 0) * (if e ∣ n then g e else 0) =
        if Nat.lcm d e ∣ n then f d * g e else 0 := by
      by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;>
        simp only [Nat.lcm_dvd_iff, hd, he, true_and, false_and, and_false, ite_true, ite_false,
          mul_zero, zero_mul]
    have hf :
      (Finset.Ioc 0 X).filter (fun n ↦ Nat.lcm d e ∣ n) =
        (Finset.range (X + 1)).filter (fun n ↦ n ≠ 0 ∧ Nat.lcm d e ∣ n) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range, Nat.lt_succ_iff,
        Nat.pos_iff_ne_zero]
      simp only [and_assoc, and_left_comm]
    simp only [he, ← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, Nat.card_multiples']
  simp only [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.Ioc 0 X) (t := E)]
  have hs (e : ℕ) :
    ∑ n ∈ Finset.Ioc 0 X, ∑ d ∈ D, (if d ∣ n then f d else 0) * (if e ∣ n then g e else 0) =
      ∑ d ∈ D, ((X / (Nat.lcm d e) : ℕ) : ℝ) * (f d * g e) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun d _ ↦ h d e)
  simp only [hs]
  exact Finset.sum_comm

/-- For positive inputs the supported Graham divisor sum can be enumerated
over multiples of each divisor up to the upper cutoff. -/
theorem graham_sum_eq_filtered {U V n : ℕ} (hUV : U ≤ V) (hn₀ : 0 < n) :
    ∑ d ∈ n.divisors, grahamWeight U V d =
      ∑ d ∈ (Finset.Icc 1 V).filter (fun d ↦ d ∣ n), grahamWeight U V d := by
  have he : n.divisors.filter (fun d ↦ d ≤ V) = (Finset.Icc 1 V).filter (fun d ↦ d ∣ n) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdn, hdV⟩ := Finset.mem_filter.mp hd
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdn, hdV⟩, Nat.dvd_of_mem_divisors hdn⟩
    · intro hd
      obtain ⟨hdV, hdn⟩ := Finset.mem_filter.mp hd
      exact
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdn, ne_of_gt hn₀⟩, (Finset.mem_Icc.mp hdV).2⟩
  rw [← he, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d ≤ V
  · rw [ite_eq_left hd]
  · have hU : ¬d ≤ U := fun h ↦ hd (h.trans hUV)
    simp only [hd, hU, ite_false, grahamWeight, logMobiusWeight, sub_self]

/-- The exact finite mean square of the two-cutoff sieve weights is a
double sum over positive divisors up to `V`. This is the arithmetic identity
to which the Barban–Vehov mean-square estimate applies. -/
theorem graham_mean_square_eq {U V : ℕ} (hUV : U ≤ V) (X : ℕ) :
    (∑ n ∈ Finset.Ioc 0 X, (∑ d ∈ n.divisors, grahamWeight U V d) ^ 2) =
      ∑ d ∈ Finset.Icc 1 V,
        ∑ e ∈ Finset.Icc 1 V,
          ((X / (Nat.lcm d e) : ℕ) : ℝ) * (grahamWeight U V d * grahamWeight U V e) := by
  have h (n : ℕ) (hn : n ∈ Finset.Ioc 0 X) :
    ∑ d ∈ n.divisors, grahamWeight U V d =
      ∑ d ∈ (Finset.Icc 1 V).filter (fun d ↦ d ∣ n), grahamWeight U V d :=
    graham_sum_eq_filtered hUV (Finset.mem_Ioc.mp hn).1
  calc
    _ =
        ∑ n ∈ Finset.Ioc 0 X,
          (∑ d ∈ (Finset.Icc 1 V).filter (fun d ↦ d ∣ n), grahamWeight U V d) *
            (∑ d ∈ (Finset.Icc 1 V).filter (fun d ↦ d ∣ n), grahamWeight U V d) :=
      by
      apply Finset.sum_congr rfl
      intro n hn
      rw [h n hn, pow_two]
    _ = _ := divisor_weight_bilinear X _ _ _ _

/-- Replacing an integer multiple count by the real quotient costs at
most one. This is the rounding contribution of a single divisor pair. -/
private theorem multiple_count_error_le (X m : ℕ) : |((X / m : ℕ) : ℝ) - (X : ℝ) / m| ≤ 1 := by
  have hq : 0 ≤ (X : ℝ) / m := div_nonneg (Nat.cast_nonneg X) (Nat.cast_nonneg m)
  have hf := Nat.lt_floor_add_one ((X : ℝ) / m)
  rw [Nat.floor_div_natCast, Nat.floor_natCast] at hf
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_div_le (α := ℝ)))]
  linarith only [hf]

/-- The exact two-cutoff mean square differs from the real least-common-
multiple quadratic form, scaled by `X`, by at most the square of the
sum of absolute coefficients. Apply the rounding bound to each pair. -/
theorem graham_mean_square_rounding {U V : ℕ} (hUV : U ≤ V) (X : ℕ) :
    |(∑ n ∈ Finset.Ioc 0 X, (∑ d ∈ n.divisors, grahamWeight U V d) ^ 2) -
          (X : ℝ) *
            ∑ d ∈ Finset.Icc 1 V,
              ∑ e ∈ Finset.Icc 1 V, grahamWeight U V d * grahamWeight U V e / (Nat.lcm d e : ℝ)| ≤
      (∑ d ∈ Finset.Icc 1 V, |grahamWeight U V d|) ^ 2 := by
  let S := Finset.Icc 1 V
  let f := grahamWeight U V
  let r (d e : ℕ) := ((X / (Nat.lcm d e) : ℕ) : ℝ) - (X : ℝ) / (Nat.lcm d e : ℝ)
  have he :
    (∑ d ∈ S, ∑ e ∈ S, ((X / (Nat.lcm d e) : ℕ) : ℝ) * (f d * f e)) -
        (X : ℝ) * (∑ d ∈ S, ∑ e ∈ S, f d * f e / (Nat.lcm d e : ℝ)) =
      ∑ d ∈ S, ∑ e ∈ S, r d e * (f d * f e) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro e _
    dsimp only [r]
    simp only [div_eq_mul_inv]
    ring
  rw [graham_mean_square_eq hUV X, he, pow_two, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro d _
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro e _
  rw [abs_mul, abs_mul]
  exact
    (mul_le_mul_of_nonneg_right (multiple_count_error_le X (Nat.lcm d e))
          (mul_nonneg (abs_nonneg (f d)) (abs_nonneg (f e)))).trans_eq
      (one_mul _)

/-- The reciprocal least-common-multiple quadratic form diagonalizes
into a totient-weighted sum of squares. Apply `sum_totient` to the common
divisors and rearrange the finite sums. -/
theorem lcm_quadratic_eq_totient (V : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ Finset.Icc 1 V, ∑ e ∈ Finset.Icc 1 V, f d * f e / (Nat.lcm d e : ℝ)) =
      ∑ k ∈ Finset.Icc 1 V,
        (k.totient : ℝ) * (∑ d ∈ (Finset.Icc 1 V).filter (fun d ↦ k ∣ d), f d / d) ^ 2 := by
  let S := Finset.Icc 1 V
  let a (k d : ℕ) : ℝ := if k ∣ d then f d / d else 0
  have hp (d e : ℕ) (hd : d ∈ S) (he : e ∈ S) :
    f d * f e / (Nat.lcm d e : ℝ) = ∑ k ∈ S, (k.totient : ℝ) * (a k d * a k e) := by
    have hd₀ := (Finset.mem_Icc.mp hd).1
    have hg₀ := Nat.gcd_pos_of_pos_left e hd₀
    have hD : S.filter (fun k ↦ k ∣ d.gcd e) = (d.gcd e).divisors := by
      ext k
      constructor
      · intro hk
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hk).2, ne_of_gt hg₀⟩
      · intro hk
        have hkd := (Nat.dvd_of_mem_divisors hk).trans (Nat.gcd_dvd_left d e)
        exact
          Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr
                ⟨Nat.pos_of_mem_divisors hk,
                  (Nat.le_of_dvd hd₀ hkd).trans (Finset.mem_Icc.mp hd).2⟩,
              Nat.dvd_of_mem_divisors hk⟩
    have hφ : ∑ k ∈ (d.gcd e).divisors, (k.totient : ℝ) = (d.gcd e : ℝ) := by
      exact_mod_cast Nat.sum_totient (d.gcd e)
    have hterm (k : ℕ) :
      (k.totient : ℝ) * (a k d * a k e) =
        if k ∣ d.gcd e then (k.totient : ℝ) * ((f d / d) * (f e / e)) else 0 := by
      by_cases hd' : k ∣ d <;> by_cases he' : k ∣ e <;>
        simp only [a, Nat.dvd_gcd_iff, hd', he', true_and, false_and, and_false, ite_true,
          ite_false, mul_zero, zero_mul]
    rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), ← Finset.sum_filter, hD, ← Finset.sum_mul, hφ,
      div_mul_div_comm, ← Nat.cast_mul, ← Nat.gcd_mul_lcm, Nat.cast_mul, mul_comm (d.gcd e : ℝ),
      div_mul_eq_mul_div, mul_comm (f d * f e),
      mul_div_mul_left _ _ (ne_of_gt (Nat.cast_pos.mpr hg₀))]
  calc
    _ = ∑ d ∈ S, ∑ e ∈ S, ∑ k ∈ S, (k.totient : ℝ) * (a k d * a k e) := by
      exact Finset.sum_congr rfl (fun d hd ↦ Finset.sum_congr rfl (fun e he ↦ hp d e hd he))
    _ = ∑ k ∈ S, ∑ d ∈ S, ∑ e ∈ S, (k.totient : ℝ) * (a k d * a k e) := by
      conv_lhs =>
        enter [2, d]
        rw [Finset.sum_comm]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [pow_two, Finset.sum_filter, ← Finset.mul_sum, ← Finset.sum_mul, a, S]

/-- The Graham mean square is the sum of a nonnegative totient quadratic
form times the summation limit and a finite floor error. This gives the
arithmetic reduction for estimating the two-cutoff weights. -/
theorem graham_mean_square_totient {U V : ℕ} (hUV : U ≤ V) (X : ℕ) :
    |(∑ n ∈ Finset.Ioc 0 X, (∑ d ∈ n.divisors, grahamWeight U V d) ^ 2) -
          (X : ℝ) *
            ∑ k ∈ Finset.Icc 1 V,
              (k.totient : ℝ) *
                (∑ d ∈ (Finset.Icc 1 V).filter (fun d ↦ k ∣ d), grahamWeight U V d / d) ^ 2| ≤
      (∑ d ∈ Finset.Icc 1 V, |grahamWeight U V d|) ^ 2 := by
  rw [← lcm_quadratic_eq_totient]
  exact graham_mean_square_rounding hUV X

/-- Reindex the positive multiples of `k` up to `V` by their quotients.
The divisor is positive, so multiplication is injective and the quotient
bound is exactly the natural division `V / k`. -/
theorem sum_multiples_eq_quotient {A : Type*} [AddCommMonoid A] {k : ℕ} (hk : 0 < k) (V : ℕ)
    (f : ℕ → A) :
    (∑ d ∈ (Finset.Icc 1 V).filter (fun d ↦ k ∣ d), f d) =
      ∑ m ∈ Finset.Icc 1 (V / k), f (k * m) := by
  symm
  refine Finset.sum_bij (fun m _ ↦ k * m) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro m hm
    obtain ⟨hm₀, hmV⟩ := Finset.mem_Icc.mp hm
    exact
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr
            ⟨Nat.mul_pos hk hm₀, (mul_comm m k) ▸ (Nat.le_div_iff_mul_le hk).mp hmV⟩,
          dvd_mul_right k m⟩
  · intro m _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hk h
  · intro d hd
    obtain ⟨hdI, m, rfl⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd₀, hdV⟩ := Finset.mem_Icc.mp hdI
    have hm₀ : 0 < m :=
      Nat.pos_of_ne_zero (fun h ↦ (ne_of_gt (zero_lt_one.trans_le hd₀)) (by rw [h, mul_zero]))
    exact ⟨m, Finset.mem_Icc.mpr ⟨hm₀, (Nat.le_div_iff_mul_le hk).mpr ((mul_comm m k) ▸ hdV)⟩, rfl⟩

/-- The Möbius factor at a multiple of `k` splits into the product of the
two factors if the quotient is coprime to `k`. Otherwise the multiple
is not squarefree and has zero Möbius weight. -/
theorem moebius_mul_filter_coprime (k m : ℕ) :
    ArithmeticFunction.moebius (k * m) =
      if k.Coprime m then ArithmeticFunction.moebius k * ArithmeticFunction.moebius m else 0 := by
  by_cases h : k.Coprime m
  · rw [ite_eq_left h]
    exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h
  · rw [ite_eq_right h]
    exact
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree
        (fun hs ↦ h (Nat.coprime_iff_isRelPrime.mpr (IsRelPrime.of_squarefree_mul hs)))

/-- The reciprocal Möbius sum at a real quotient scale, smoothed with
the logarithm and restricted to integers coprime to `k`. This is the
inner sum in the diagonal Graham quadratic form. -/
noncomputable def coprimeLogMobiusSum (k : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun m ↦ k.Coprime m),
    (ArithmeticFunction.moebius m : ℝ) / m * Real.log (t / m)

/-- The inner reciprocal sum over multiples of `k` factors by
`μ(k)/k` and leaves a coprime logarithmic Möbius sum at `V/k`. -/
theorem logMobius_multiples_eq {k : ℕ} (hk : 0 < k) (V : ℕ) :
    (∑ d ∈ (Finset.Icc 1 V).filter (fun d ↦ k ∣ d), logMobiusWeight V d / d) =
      (ArithmeticFunction.moebius k : ℝ) / k * coprimeLogMobiusSum k ((V : ℝ) / k) := by
  rw [sum_multiples_eq_quotient hk, coprimeLogMobiusSum, Nat.floor_div_natCast, Nat.floor_natCast,
    Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hmk := (Nat.le_div_iff_mul_le hk).mp (Finset.mem_Icc.mp hm).2
  have hkm : k * m ≤ V := (mul_comm m k) ▸ hmk
  rw [logMobiusWeight, ite_eq_left hkm, moebius_mul_filter_coprime, Nat.cast_mul, div_div]
  by_cases h : k.Coprime m
  · rw [ite_eq_left h, ite_eq_left h, Int.cast_mul]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · simp only [h, ite_false, Int.cast_zero, zero_mul, zero_div, mul_zero]

/-- The two-cutoff diagonal coefficient is the difference of the coprime
logarithmic Möbius sums at the two quotient scales. Truncation at the
larger cutoff includes both sums because the smaller weight vanishes above it. -/
theorem graham_multiples_eq {k U V : ℕ} (hk : 0 < k) (hUV : U ≤ V) :
    (∑ d ∈ (Finset.Icc 1 V).filter (fun d ↦ k ∣ d), grahamWeight U V d / d) =
      (ArithmeticFunction.moebius k : ℝ) / k *
        (coprimeLogMobiusSum k ((V : ℝ) / k) - coprimeLogMobiusSum k ((U : ℝ) / k)) := by
  let F (z : ℕ) := (Finset.Icc 1 z).filter (fun d ↦ k ∣ d)
  have hsub : F U ⊆ F V := Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hUV)
  have he : (∑ d ∈ F U, logMobiusWeight U d / d) = ∑ d ∈ F V, logMobiusWeight U d / d := by
    apply Finset.sum_subset hsub
    intro d hd hd'
    have h := Finset.mem_filter.mp hd
    have hdu : ¬d ≤ U := fun hdU ↦
      hd' (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h.1).1, hdU⟩, h.2⟩)
    rw [logMobiusWeight, ite_eq_right hdu, zero_div]
  simp only [grahamWeight, sub_div, Finset.sum_sub_distrib]
  change (∑ d ∈ F V, _) - (∑ d ∈ F V, _) = _
  rw [← he, logMobius_multiples_eq hk, logMobius_multiples_eq hk, mul_sub]

/-- Express the Graham mean-square main term entirely in coprime
logarithmic Möbius sums at the two quotient scales. The remainder is the
same finite rounding bound as in the least-common-multiple expansion. -/
theorem graham_mean_square_coprime {U V : ℕ} (hUV : U ≤ V) (X : ℕ) :
    |(∑ n ∈ Finset.Ioc 0 X, (∑ d ∈ n.divisors, grahamWeight U V d) ^ 2) -
          (X : ℝ) *
            ∑ k ∈ Finset.Icc 1 V,
              (k.totient : ℝ) *
                ((ArithmeticFunction.moebius k : ℝ) / k *
                    (coprimeLogMobiusSum k ((V : ℝ) / k) - coprimeLogMobiusSum k ((U : ℝ) / k))) ^
                  2| ≤
      (∑ d ∈ Finset.Icc 1 V, |grahamWeight U V d|) ^ 2 := by
  have he :=
    Finset.sum_congr (s₁ := Finset.Icc 1 V) rfl
      (fun k hk ↦
        congrArg (fun z : ℝ ↦ (k.totient : ℝ) * z ^ 2)
          (graham_multiples_eq (Finset.mem_Icc.mp hk).1 hUV))
  rw [← he]
  exact graham_mean_square_totient hUV X

/-- For a positive cutoff, Möbius inversion turns the sum of the
integer multiple counts weighted by Möbius values into one. Expand via
the bilinear divisor identity with the second divisor fixed at one. -/
theorem sum_moebius_multiple_count {X : ℕ} (hX : 0 < X) :
    ∑ d ∈ Finset.Icc 1 X, ((X / d : ℕ) : ℝ) * (ArithmeticFunction.moebius d : ℝ) = 1 := by
  let D := Finset.Icc 1 X
  let E : Finset ℕ := {1}
  have h :=
    divisor_weight_bilinear X D E (fun d ↦ (ArithmeticFunction.moebius d : ℝ)) (fun _ ↦ (1 : ℝ))
  have hE (n : ℕ) : E.filter (fun d ↦ d ∣ n) = E := by
    apply Finset.filter_true_of_mem
    intro d hd
    have he : d = 1 := Finset.mem_singleton.mp hd
    rw [he]
    exact one_dvd _
  have hD (n : ℕ) (hn : n ∈ Finset.Ioc 0 X) : D.filter (fun d ↦ d ∣ n) = n.divisors := by
    obtain ⟨hn₀, hnX⟩ := Finset.mem_Ioc.mp hn
    ext d
    constructor
    · intro hd
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, ne_of_gt hn₀⟩
    · intro hd
      have hd₀ := Nat.pos_of_mem_divisors hd
      have hdle := (Nat.le_of_dvd hn₀ (Nat.dvd_of_mem_divisors hd)).trans hnX
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd₀, hdle⟩, Nat.dvd_of_mem_divisors hd⟩
  have h₁ : (1 : ℕ) ∈ Finset.Ioc 0 X := Finset.mem_Ioc.mpr ⟨zero_lt_one, hX⟩
  have hs :
    ∑ n ∈ Finset.Ioc 0 X,
        (∑ d ∈ D.filter (fun d ↦ d ∣ n), (ArithmeticFunction.moebius d : ℝ)) *
          ∑ _ ∈ E.filter (fun d ↦ d ∣ n), (1 : ℝ) =
      1 := by
    rw [Finset.sum_eq_single 1]
    · rw [hD 1 h₁, hE, sum_moebius_divisor_real]
      simp only [E, Finset.sum_singleton, mul_one]
      rfl
    · intro n hn hne
      rw [hD n hn, sum_moebius_divisor_real, ArithmeticFunction.one_apply_ne hne, zero_mul]
    · exact fun h ↦ (h h₁).elim
  rw [hs] at h
  simpa only [D, E, Finset.sum_singleton, Nat.lcm_one_right, mul_one] using h.symm

/-- The reciprocal Möbius sum has uniform absolute bound `1 + 1/X`.
The exact floor-weighted sum is one, and the rounding error for each of
the `X` possible divisors costs at most one before dividing by `X`. -/
theorem abs_sum_moebius_div_le {X : ℕ} (hX : 0 < X) :
    |∑ d ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius d : ℝ) / d| ≤ 1 + 1 / (X : ℝ) := by
  let S := Finset.Icc 1 X
  let f (d : ℕ) : ℝ := ArithmeticFunction.moebius d
  let M := ∑ d ∈ S, f d / d
  have hX₀ : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have he : (X : ℝ) * M - 1 = ∑ d ∈ S, ((X : ℝ) / d - ((X / d : ℕ) : ℝ)) * f d := by
    rw [← sum_moebius_multiple_count hX]
    dsimp only [M, f, S]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    simp only [div_eq_mul_inv]
    ring
  have hh : |(X : ℝ) * M - 1| ≤ (X : ℝ) := by
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h :=
      Finset.sum_le_sum (s := S)
        (fun d _ ↦
          show |((X : ℝ) / d - ((X / d : ℕ) : ℝ)) * f d| ≤ (1 : ℝ) from by
            rw [abs_mul, abs_sub_comm]
            have hb : |f d| ≤ 1 := by
              dsimp only [f]
              rw [← Int.cast_abs]
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
            exact
              (mul_le_mul (multiple_count_error_le X d) hb (abs_nonneg _) zero_le_one).trans_eq
                (one_mul 1))
    simpa only [S, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_one] using
      h
  have hM : |(X : ℝ) * M| ≤ (X : ℝ) + 1 := by
    have ht := abs_add_le ((X : ℝ) * M - 1) 1
    rw [sub_add_cancel, abs_one] at ht
    exact ht.trans (add_le_add_left hh 1)
  rw [abs_mul, abs_of_pos hX₀] at hM
  change |M| ≤ _
  rw [mul_comm (X : ℝ) |M|] at hM
  have hM := (le_div_iff₀ hX₀).mpr hM
  rwa [add_div, div_self (ne_of_gt hX₀)] at hM

/-- Removing a prime from the permitted Möbius factors relates the
logarithmic sums at scales `t` and `t/p`. Split off multiples of `p`,
then use squarefreeness to retain only quotients coprime to `p`. -/
theorem coprimeLogMobiusSum_adjoin_prime {k p : ℕ} (hp : p.Prime) (hkp : k.Coprime p) (t : ℝ) :
    coprimeLogMobiusSum (k * p) t =
      coprimeLogMobiusSum k t + coprimeLogMobiusSum (k * p) (t / p) / p := by
  let S := Finset.Icc 1 ⌊t⌋₊
  let f (m : ℕ) : ℝ := (ArithmeticFunction.moebius m : ℝ) / m * Real.log (t / m)
  let K := S.filter (fun m ↦ k.Coprime m)
  have hsplit := Finset.sum_filter_add_sum_filter_not K (fun m ↦ p ∣ m) f
  have hnon : K.filter (fun m ↦ ¬p ∣ m) = S.filter (fun m ↦ (k * p).Coprime m) := by
    ext m
    simp only [K, Finset.mem_filter, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd, and_assoc]
  have hmul :
    K.filter (fun m ↦ p ∣ m) = (S.filter (fun m ↦ p ∣ m)).filter (fun m ↦ k.Coprime m) := by
    ext m
    simp only [K, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have hmultiples :
    ∑ m ∈ K.filter (fun m ↦ p ∣ m), f m = -(coprimeLogMobiusSum (k * p) (t / p) / p) := by
    rw [hmul, Finset.sum_filter, sum_multiples_eq_quotient hp.pos, coprimeLogMobiusSum,
      Nat.floor_div_natCast, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    have hc : k.Coprime (p * m) ↔ k.Coprime m := by
      rw [Nat.coprime_mul_iff_right]
      exact ⟨And.right, fun h ↦ ⟨hkp, h⟩⟩
    simp only [hc, f, moebius_mul_filter_coprime, Nat.coprime_mul_iff_left]
    by_cases hk : k.Coprime m <;> by_cases hm : p.Coprime m
    · rw [ite_eq_left hk, ite_eq_left (And.intro hk hm), ite_eq_left hm,
        ArithmeticFunction.moebius_apply_prime hp, neg_one_mul, Int.cast_neg, Nat.cast_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring_nf
    · rw [ite_eq_left hk, ite_eq_right (fun h : _ ∧ _ ↦ hm h.2), ite_eq_right hm]
      simp only [Int.cast_zero, zero_div, zero_mul]
    · rw [ite_eq_right hk, ite_eq_right (fun h : _ ∧ _ ↦ hk h.1)]
    · rw [ite_eq_right hk, ite_eq_right (fun h : _ ∧ _ ↦ hk h.1)]
  rw [hnon, hmultiples] at hsplit
  change
    -(coprimeLogMobiusSum (k * p) (t / p) / p) + coprimeLogMobiusSum (k * p) t =
      coprimeLogMobiusSum k t at hsplit
  linarith only [hsplit]

/-- Iterating prime removal expresses the coprime sum as a geometric
sum of scaled evaluations, plus the last scaled remainder. -/
theorem coprimeLogMobiusSum_prime_iter {k p : ℕ} (hp : p.Prime) (hkp : k.Coprime p) (t : ℝ)
    (N : ℕ) :
    coprimeLogMobiusSum (k * p) t =
      (∑ j ∈ Finset.range N, coprimeLogMobiusSum k (t / (p : ℝ) ^ j) / (p : ℝ) ^ j) +
        coprimeLogMobiusSum (k * p) (t / (p : ℝ) ^ N) / (p : ℝ) ^ N := by
  induction N with
  | zero => rw [Finset.range_zero, Finset.sum_empty, pow_zero, div_one, div_one, zero_add]
  | succ N ih =>
    calc
      _ =
          (∑ j ∈ Finset.range N, coprimeLogMobiusSum k (t / (p : ℝ) ^ j) / (p : ℝ) ^ j) +
            coprimeLogMobiusSum (k * p) (t / (p : ℝ) ^ N) / (p : ℝ) ^ N :=
        ih
      _ = _ := by
        rw [coprimeLogMobiusSum_adjoin_prime hp hkp (t / (p : ℝ) ^ N), Finset.sum_range_succ,
          pow_succ, add_div, div_div, div_div, mul_comm (p : ℝ) ((p : ℝ) ^ N), add_assoc]

/-- Once the last quotient scale is below one, the finite prime-removal
expansion has no remainder, since there are no positive indices to sum. -/
theorem coprimeLogMobiusSum_prime_sum {k p : ℕ} (hp : p.Prime) (hkp : k.Coprime p) {t : ℝ} {N : ℕ}
    (ht : t < (p : ℝ) ^ N) :
    coprimeLogMobiusSum (k * p) t =
      ∑ j ∈ Finset.range N, coprimeLogMobiusSum k (t / (p : ℝ) ^ j) / (p : ℝ) ^ j := by
  have hpN := pow_pos (Nat.cast_pos.mpr hp.pos : 0 < (p : ℝ)) N
  have ht' : t / (p : ℝ) ^ N < 1 := (div_lt_iff₀ hpN).mpr (by rwa [one_mul])
  have hz : coprimeLogMobiusSum (k * p) (t / (p : ℝ) ^ N) = 0 := by
    rw [coprimeLogMobiusSum, Nat.floor_eq_zero.mpr ht', Finset.Icc_eq_empty (by decide : ¬1 ≤ 0),
      Finset.filter_empty, Finset.sum_empty]
  rw [coprimeLogMobiusSum_prime_iter hp hkp t N, hz, zero_div, add_zero]

/-- The reciprocal Möbius convolution with the harmonic sum is exactly
one at a positive cutoff. Group the pair `d,m` by the product `d*m`;
at each product the divisor sum of Möbius is the convolution identity. -/
theorem sum_moebius_harmonic_eq_one {X : ℕ} (hX : 0 < X) :
    ∑ d ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius d : ℝ) / d * harmonic (X / d) = 1 := by
  let S := Finset.Icc 1 X
  let μ (d : ℕ) : ℝ := ArithmeticFunction.moebius d
  have h (d : ℕ) (hd : d ∈ S) :
    μ d / d * harmonic (X / d) = ∑ n ∈ S.filter (fun n ↦ d ∣ n), μ d / n := by
    rw [sum_multiples_eq_quotient (Finset.mem_Icc.mp hd).1, harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.mul_sum, Nat.cast_mul]
    apply Finset.sum_congr rfl
    intro m _
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  calc
    _ = ∑ d ∈ S, ∑ n ∈ S.filter (fun n ↦ d ∣ n), μ d / n := Finset.sum_congr rfl h
    _ = ∑ n ∈ S, ∑ d ∈ S.filter (fun d ↦ d ∣ n), μ d / n := by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    _ = ∑ n ∈ S, (1 : ArithmeticFunction ℝ) n / n := by
      apply Finset.sum_congr rfl
      intro n hn
      have he : S.filter (fun d ↦ d ∣ n) = n.divisors := by
        have hn₀ := (Finset.mem_Icc.mp hn).1
        ext d
        constructor
        · intro hd
          exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, ne_of_gt hn₀⟩
        · intro hd
          have hf := Nat.dvd_of_mem_divisors hd
          exact
            Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr
                  ⟨Nat.pos_of_mem_divisors hd,
                    (Nat.le_of_dvd hn₀ hf).trans (Finset.mem_Icc.mp hn).2⟩,
                hf⟩
      rw [he, ← Finset.sum_div, sum_moebius_divisor_real]
    _ = _ := by
      rw [Finset.sum_eq_single 1]
      · rw [Nat.cast_one, div_one]
        rfl
      · intro n _ hn
        rw [ArithmeticFunction.one_apply_ne hn, zero_div]
      · exact fun h ↦ (h (Finset.mem_Icc.mpr ⟨le_rfl, hX⟩)).elim

/-- Replacing the harmonic number at the floor of a real argument by
the logarithm and Euler's constant costs at most `2/y` for `y ≥ 1`. -/
private theorem harmonic_floor_log_error {y : ℝ} (hy : 1 ≤ y) :
    |(harmonic ⌊y⌋₊ : ℝ) - Real.log y - Real.eulerMascheroniConstant| ≤ 2 / y := by
  let m := ⌊y⌋₊
  have hm₁ : 1 ≤ m := Nat.le_floor (by simpa only [Nat.cast_one] using hy)
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hm₁)
  have hmf : (m : ℝ) ≤ y := Nat.floor_le (zero_le_one.trans hy)
  have hfm : y ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one y).le
  have hlog₁ := Real.log_le_log hm₀ hmf
  have hlog₂ := Real.log_le_log (zero_lt_one.trans_le hy) hfm
  have hg₁ := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant m).le
  have hg₂ := (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' m).le
  rw [Real.eulerMascheroniSeq] at hg₁
  rw [Real.eulerMascheroniSeq', ite_eq_right (ne_of_gt (zero_lt_one.trans_le hm₁))] at hg₂
  have hb : Real.log ((m : ℝ) + 1) - Real.log m ≤ 1 / (m : ℝ) := by
    rw [← Real.log_div (ne_of_gt (add_pos_of_pos_of_nonneg hm₀ zero_le_one)) (ne_of_gt hm₀)]
    have h := Real.log_le_sub_one_of_pos (div_pos (add_pos_of_pos_of_nonneg hm₀ zero_le_one) hm₀)
    rw [add_div, div_self (ne_of_gt hm₀)] at h ⊢
    linarith only [h]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  have hc : 1 / (m : ℝ) ≤ 2 / y := by
    apply (div_le_div_iff₀ hm₀ (zero_lt_one.trans_le hy)).mpr
    linarith only [hfm, hm']
  change |(harmonic m : ℝ) - Real.log y - Real.eulerMascheroniConstant| ≤ _
  exact (abs_le.mpr ⟨by linarith only [hg₂, hlog₂, hb], by linarith only [hg₁, hlog₁, hb]⟩).trans hc

/-- The unrestricted logarithmic Möbius sum is bounded uniformly.
Replace each logarithm by a harmonic number minus Euler's constant.
The harmonic convolution is exact and the floor error costs at most two. -/
theorem abs_logMobiusSum_one_le (t : ℝ) : |coprimeLogMobiusSum 1 t| ≤ 5 := by
  by_cases ht : 1 ≤ t
  · let X := ⌊t⌋₊
    let S := Finset.Icc 1 X
    let f (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ) / d
    let M := ∑ d ∈ S, f d
    let e (d : ℕ) : ℝ := (harmonic (X / d) : ℝ) - Real.log (t / d) - Real.eulerMascheroniConstant
    have ht₀ := zero_lt_one.trans_le ht
    have hX : 0 < X := Nat.le_floor (by simpa only [Nat.cast_one] using ht)
    have hsum := sum_moebius_harmonic_eq_one hX
    have he :
      coprimeLogMobiusSum 1 t = 1 - Real.eulerMascheroniConstant * M - ∑ d ∈ S, f d * e d := by
      rw [coprimeLogMobiusSum, Finset.filter_true_of_mem (fun i _ ↦ Nat.coprime_one_left i)]
      change (∑ d ∈ S, f d * Real.log (t / d)) = _
      rw [← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [f, e]
      ring
    have herr : |∑ d ∈ S, f d * e d| ≤ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hb (d : ℕ) (hd : d ∈ S) : |f d * e d| ≤ 2 / t := by
        obtain ⟨hd₀, hdX⟩ := Finset.mem_Icc.mp hd
        have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd₀
        have hdt : (d : ℝ) ≤ t := (Nat.cast_le.mpr hdX).trans (Nat.floor_le ht₀.le)
        have he' : |e d| ≤ 2 / (t / d) := by
          have h := harmonic_floor_log_error ((one_le_div hdpos).mpr hdt)
          rwa [Nat.floor_div_natCast] at h
        have hf : |f d| ≤ 1 / (d : ℝ) := by
          dsimp only [f]
          rw [abs_div, abs_of_pos hdpos, ← Int.cast_abs]
          exact
            div_le_div_of_nonneg_right
              (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)) hdpos.le
        rw [abs_mul]
        refine (mul_le_mul hf he' (abs_nonneg _) (div_nonneg zero_le_one hdpos.le)).trans_eq ?_
        rw [div_div_eq_mul_div, div_mul_eq_mul_div, one_mul, mul_comm (2 : ℝ), mul_div_assoc,
          mul_comm (d : ℝ), mul_div_cancel_right₀ _ (ne_of_gt hdpos)]
      have hs := Finset.sum_le_sum hb
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at hs
      refine
        hs.trans
          ((mul_le_mul_of_nonneg_right (Nat.floor_le ht₀.le)
                (div_nonneg (by norm_num only) ht₀.le)).trans_eq
            ?_)
      rw [mul_comm t, div_mul_cancel₀ _ (ne_of_gt ht₀)]
    have hM : |M| ≤ 2 :=
      (abs_sum_moebius_div_le hX).trans
        (by
          have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
          linarith only [(div_le_one (zero_lt_one.trans_le hX₁)).mpr hX₁])
    have hγ₀ :=
      (half_pos (by norm_num only : (0 : ℝ) < 1)).trans Real.one_half_lt_eulerMascheroniConstant
    have hγ : |Real.eulerMascheroniConstant| ≤ 1 := by
      rw [abs_of_pos hγ₀]
      linarith only [Real.eulerMascheroniConstant_lt_two_thirds]
    rw [he]
    have h1 := abs_add_le (1 - Real.eulerMascheroniConstant * M) (-(∑ d ∈ S, f d * e d))
    have h2 := abs_add_le (1 : ℝ) (-(Real.eulerMascheroniConstant * M))
    rw [← sub_eq_add_neg, abs_neg] at h1
    rw [← sub_eq_add_neg, abs_one, abs_neg, abs_mul] at h2
    linarith only [h1, h2, herr, mul_le_mul hγ hM (abs_nonneg _) zero_le_one]
  · rw [coprimeLogMobiusSum, Nat.floor_eq_zero.mpr (lt_of_not_ge ht),
      Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.filter_empty, Finset.sum_empty, abs_zero]
    norm_num only

/-- Adjoining a coprime prime multiplies any uniform absolute bound on
the smoothed sum by at most `p/(p-1)`. Dominate the finite expansion by
the full nonnegative geometric series. -/
theorem abs_coprimeLogMobius_adjoin_le {p k : ℕ} (hp : p.Prime) (hkp : k.Coprime p) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ t : ℝ, |coprimeLogMobiusSum k t| ≤ B) (t : ℝ) :
    |coprimeLogMobiusSum (k * p) t| ≤ B * ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hp₁ : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp₀ := zero_lt_one.trans hp₁
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt hp₁).eventually_gt_atTop t)
  rw [coprimeLogMobiusSum_prime_sum hp hkp (hN N le_rfl)]
  have hgeo := hasSum_geometric_of_lt_one (inv_nonneg.mpr hp₀.le) ((inv_lt_one₀ hp₀).mpr hp₁)
  have hsum :=
    (hgeo.summable.sum_le_tsum (Finset.range N)
          (fun n _ ↦ pow_nonneg (inv_nonneg.mpr hp₀.le) n)).trans_eq
      hgeo.tsum_eq
  have he : (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
    have hd : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by
      rw [sub_div, div_self (ne_of_gt hp₀), one_div]
    rw [hd, inv_div]
  calc
    _ ≤ ∑ j ∈ Finset.range N, |coprimeLogMobiusSum k (t / (p : ℝ) ^ j) / (p : ℝ) ^ j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range N, B * ((p : ℝ)⁻¹) ^ j := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_div, abs_of_nonneg (pow_nonneg hp₀.le j), inv_pow, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (h _) (pow_nonneg hp₀.le _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← he]
      exact mul_le_mul_of_nonneg_left hsum hB

/-- For squarefree restriction modulus `k`, the smoothed Möbius sum
is bounded by five times `k/φ(k)`. Begin at modulus one and use the
geometric prime-removal bound and multiplicativity of the totient. -/
theorem abs_coprimeLogMobius_le (k : ℕ) (hk : Squarefree k) (t : ℝ) :
    |coprimeLogMobiusSum k t| ≤ 5 * ((k : ℝ) / (k.totient : ℝ)) := by
  revert t hk
  induction k using induction_on_primes with
  | zero =>
    intro h
    exact (not_squarefree_zero h).elim
  | one =>
    intro _ t
    rw [Nat.totient_one, Nat.cast_one, div_one, mul_one]
    exact abs_logMobiusSum_one_le t
  | prime_mul p k hp ih =>
    intro h t
    have hkp := (Nat.coprime_iff_isRelPrime.mpr (IsRelPrime.of_squarefree_mul h)).symm
    have hB : 0 ≤ 5 * ((k : ℝ) / (k.totient : ℝ)) :=
      mul_nonneg (by norm_num only) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hb := abs_coprimeLogMobius_adjoin_le hp hkp hB (ih h.of_mul_right) t
    rw [mul_comm p k, Nat.totient_mul hkp, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hp.one_le, Nat.cast_one]
    exact
      hb.trans_eq
        (by
          simp only [div_eq_mul_inv, mul_inv_rev]; ring)

/-- The diagonal contribution at a squarefree integer is bounded by
`100/φ(k)`; nonsquarefree integers contribute zero. This applies the
uniform coprime sum estimate at both quotient scales. -/
theorem graham_diagonal_term_le {k U V : ℕ} (hk : 0 < k) :
    (k.totient : ℝ) *
        ((ArithmeticFunction.moebius k : ℝ) / k *
            (coprimeLogMobiusSum k ((V : ℝ) / k) - coprimeLogMobiusSum k ((U : ℝ) / k))) ^
          2 ≤
      if Squarefree k then 100 / (k.totient : ℝ) else 0 := by
  by_cases hs : Squarefree k
  · rw [ite_eq_left hs]
    have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hφ₀ : (0 : ℝ) < k.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hk)
    let a := coprimeLogMobiusSum k ((V : ℝ) / k)
    let b := coprimeLogMobiusSum k ((U : ℝ) / k)
    have hdiff : |a - b| ≤ 10 * ((k : ℝ) / (k.totient : ℝ)) := by
      have h := abs_add_le a (-b)
      rw [← sub_eq_add_neg, abs_neg] at h
      linarith only [h, abs_coprimeLogMobius_le k hs ((V : ℝ) / k),
        abs_coprimeLogMobius_le k hs ((U : ℝ) / k)]
    have hμ : |(ArithmeticFunction.moebius k : ℝ)| = 1 := by
      rw [← Int.cast_abs, ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs, Int.cast_one]
    have habs : |(ArithmeticFunction.moebius k : ℝ) / k * (a - b)| ≤ 10 / (k.totient : ℝ) := by
      rw [abs_mul, abs_div, hμ, abs_of_pos hk₀]
      refine (mul_le_mul_of_nonneg_left hdiff (div_nonneg zero_le_one hk₀.le)).trans_eq ?_
      rw [← mul_assoc, div_mul_eq_mul_div, one_mul, div_mul_div_comm, mul_comm (k : ℝ),
        mul_div_mul_right _ _ (ne_of_gt hk₀)]
    have hsq :=
      (sq_le_sq₀ (abs_nonneg _) (div_nonneg (by norm_num only : (0 : ℝ) ≤ 10) hφ₀.le)).mpr habs
    rw [sq_abs] at hsq
    refine (mul_le_mul_of_nonneg_left hsq hφ₀.le).trans_eq ?_
    rw [div_pow, ← mul_div_assoc, pow_two (k.totient : ℝ), mul_div_mul_left _ _ (ne_of_gt hφ₀)]
    norm_num only
  · simp only [hs, ite_false, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs,
      Int.cast_zero, zero_div, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, le_refl]

/-- The finite Graham mean square is bounded by the squarefree
reciprocal-totient sum times `100 X`, plus the coefficient rounding cost.
This bound handles all cutoffs and retains the explicit floor remainder. -/
theorem graham_mean_square_coarse {U V : ℕ} (hUV : U ≤ V) (X : ℕ) :
    (∑ n ∈ Finset.Ioc 0 X, (∑ d ∈ n.divisors, grahamWeight U V d) ^ 2) ≤
      (X : ℝ) * (∑ k ∈ (Finset.Icc 1 V).filter Squarefree, 100 / (k.totient : ℝ)) +
        (∑ d ∈ Finset.Icc 1 V, |grahamWeight U V d|) ^ 2 := by
  have h := (abs_le.mp (graham_mean_square_coprime hUV X)).2
  have hb :=
    Finset.sum_le_sum (s := Finset.Icc 1 V)
      (fun k hk ↦ graham_diagonal_term_le (U := U) (V := V) (Finset.mem_Icc.mp hk).1)
  rw [← Finset.sum_filter] at hb
  exact
    (sub_le_iff_le_add.mp h).trans
      (by
        rw [add_comm ((∑ d ∈ Finset.Icc 1 V, |grahamWeight U V d|) ^ 2)]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg X)) _)

/-- For squarefree `n`, the ratio `n/φ(n)` is the divisor sum of
reciprocal totients. Since a divisor and its complementary divisor
are coprime, their totients multiply to `φ(n)`. -/
theorem div_totient_eq_divisor_sum {n : ℕ} (hs : Squarefree n) :
    (n : ℝ) / (n.totient : ℝ) = ∑ d ∈ n.divisors, 1 / (d.totient : ℝ) := by
  have hφ : (∑ d ∈ n.divisors, ((n / d).totient : ℝ)) = n := by
    rw [Nat.sum_div_divisors n (fun d ↦ (d.totient : ℝ))]
    exact_mod_cast Nat.sum_totient n
  rw [← hφ, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hdn := Nat.dvd_of_mem_divisors hd
  have hdc := Nat.div_mul_cancel hdn
  have hsf : Squarefree (n / d * d) := by
    rw [hdc]; exact hs
  have hco : (n / d).Coprime d := Nat.coprime_iff_isRelPrime.mpr (IsRelPrime.of_squarefree_mul hsf)
  have hmul := Nat.totient_mul hco
  rw [hdc] at hmul
  have hφd : 0 < ((n / d).totient : ℝ) := by
    apply Nat.cast_pos.mpr
    exact
      Nat.totient_pos.mpr
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hdn)
          (Nat.pos_of_mem_divisors hd))
  rw [hmul, Nat.cast_mul]
  simpa only [mul_one] using mul_div_mul_left (1 : ℝ) (d.totient : ℝ) (ne_of_gt hφd)

/-- The cumulative squarefree totient ratio is bounded by the
reciprocal divisor mass times the cutoff. On expanding by divisors,
a divisor `d` contributes to at most `X/d` of the integers. -/
theorem sum_squarefree_totient_ratio_le (X : ℕ) :
    (∑ n ∈ (Finset.Icc 1 X).filter Squarefree, (n : ℝ) / (n.totient : ℝ)) ≤
      (X : ℝ) * ∑ d ∈ (Finset.Icc 1 X).filter Squarefree, 1 / ((d : ℝ) * (d.totient : ℝ)) := by
  let S := (Finset.Icc 1 X).filter Squarefree
  have hN : Finset.Icc 1 X = Finset.Ioc 0 X := by
    ext n
    exact Iff.rfl
  have hD (n : ℕ) (hn : n ∈ S) : S.filter (fun d ↦ d ∣ n) = n.divisors := by
    obtain ⟨hnI, hnS⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn₀, hnX⟩ := Finset.mem_Icc.mp hnI
    ext d
    constructor
    · intro hd
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, ne_of_gt (zero_lt_one.trans_le hn₀)⟩
    · intro hd
      have hdn := Nat.dvd_of_mem_divisors hd
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd hn₀ hdn).trans hnX⟩,
                hnS.squarefree_of_dvd hdn⟩,
            hdn⟩
  let f (d : ℕ) := 1 / (d.totient : ℝ)
  have h :
    ∑ n ∈ Finset.Ioc 0 X, ∑ d ∈ S.filter (fun d ↦ d ∣ n), f d =
      ∑ d ∈ S, ((X / d : ℕ) : ℝ) * f d := by
    have h := divisor_weight_bilinear X S {1} f (fun _ ↦ 1)
    have he (n : ℕ) : ({1} : Finset ℕ).filter (fun e ↦ e ∣ n) = {1} :=
      Finset.filter_true_of_mem (fun e he ↦ (Finset.mem_singleton.mp he).symm ▸ one_dvd n)
    simpa only [he, Finset.sum_singleton, Nat.lcm_one_right, mul_one] using h
  calc
    _ = ∑ n ∈ S, ∑ d ∈ S.filter (fun d ↦ d ∣ n), f d := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hD n hn]
      exact div_totient_eq_divisor_sum (Finset.mem_filter.mp hn).2
    _ ≤ ∑ n ∈ Finset.Ioc 0 X, ∑ d ∈ S.filter (fun d ↦ d ∣ n), f d :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (by
          rw [← hN]; exact Finset.filter_subset _ _)
        (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _))
    _ = _ := h
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro d _
      refine
        (mul_le_mul_of_nonneg_right (Nat.cast_div_le (α := ℝ))
              (div_nonneg zero_le_one (Nat.cast_nonneg d.totient))).trans_eq
          ?_
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring

/-- A squarefree reciprocal-totient coefficient divided by its index
is at most its divisor count times the inverse square of the index. -/
private theorem inv_mul_totient_le_divisors {d : ℕ} (hs : Squarefree d) :
    1 / ((d : ℝ) * (d.totient : ℝ)) ≤ (d.divisors.card : ℝ) / (d : ℝ) ^ 2 := by
  have hd : 0 < d := Nat.pos_of_ne_zero hs.ne_zero
  have hc : d.divisors.card = 2 ^ d.primeFactors.card := by
    rw [Nat.card_divisors hs.ne_zero, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hp', hpd, _⟩ := Nat.mem_primeFactors.mp hp
    rw [Nat.factorization_eq_one_of_squarefree hs hp' hpd]
  have hc' : (d.divisors.card : ℝ) = (2 : ℝ) ^ d.primeFactors.card := by exact_mod_cast hc
  have h := NumberTheory.TotientProductBounds.inv_totient_le_two_pow_factors_div hd
  rw [← hc'] at h
  have hb := div_le_div_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) d)
  simpa only [div_div, pow_two, mul_comm (d.totient : ℝ)] using hb

/-- The least-common-multiple quadratic form with reciprocal weights has bounded mass.
The totient decomposition replaces each multiple sum by a reciprocal-square sum. -/
private theorem reciprocal_weighted_lcm_le (N : ℕ) (hN : 0 < N) :
    (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, ((a : ℝ)⁻¹ * (b : ℝ)⁻¹) / (a.lcm b : ℝ)) ≤ 8 := by
  rw [lcm_quadratic_eq_totient N (fun d ↦ (d : ℝ)⁻¹)]
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 N, 4 * ((d : ℝ) ^ 2)⁻¹ := by
      apply Finset.sum_le_sum
      intro d hd
      have hd₁ : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hd).1
      have hd₀ := zero_lt_one.trans_le hd₁
      let s := ∑ a ∈ (Finset.Icc 1 N).filter (fun a ↦ d ∣ a), (a : ℝ)⁻¹ / a
      have hs₀ : 0 ≤ s :=
        Finset.sum_nonneg fun a _ ↦
          div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg a)) (Nat.cast_nonneg a)
      have hs : s ≤ 2 * ((d : ℝ) ^ 2)⁻¹ := by
        dsimp only [s]
        rw [sum_multiples_eq_quotient (Finset.mem_Icc.mp hd).1, mul_comm 2]
        simp only [Nat.cast_mul, div_eq_mul_inv, ← pow_two, mul_pow, mul_inv_rev]
        calc
          _ = ((d : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 (N / d), ((m : ℝ) ^ 2)⁻¹ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [inv_pow, inv_pow, mul_comm]
          _ ≤ ((d : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 N, ((m : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_right (Nat.div_le_self N d))
                (fun _ _ _ ↦ inv_nonneg.mpr (sq_nonneg _)))
              (inv_nonneg.mpr (sq_nonneg _))
          _ ≤ _ :=
            mul_le_mul_of_nonneg_left (reciprocalSquareSum_Icc_le_two N hN)
              (inv_nonneg.mpr (sq_nonneg _))
      calc
        _ ≤ (d : ℝ) * (2 * ((d : ℝ) ^ 2)⁻¹) ^ 2 :=
          mul_le_mul (Nat.cast_le.mpr (Nat.totient_le d)) (pow_le_pow_left₀ hs₀ hs 2) (sq_nonneg _)
            hd₀.le
        _ ≤ _ := by
          have hp : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by
            rw [pow_succ]
            exact le_mul_of_one_le_right (sq_nonneg _) hd₁
          calc
            _ = 4 * ((d : ℝ) ^ 3)⁻¹ := by
              rw [mul_pow, ← inv_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide,
                show (2 : ℝ) ^ 2 = 4 by norm_num only, pow_succ ((d : ℝ)⁻¹) 3, inv_pow]
              calc
                _ = ((d : ℝ) * (d : ℝ)⁻¹) * (4 * ((d : ℝ) ^ 3)⁻¹) := by ac_rfl
                _ = _ := by rw [mul_inv_cancel₀ hd₀.ne', one_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hd₀) hp) (by norm_num only)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact
        (mul_le_mul_of_nonneg_left (reciprocalSquareSum_Icc_le_two N hN)
              (by norm_num only : (0 : ℝ) ≤ 4)).trans_eq
          (by norm_num only)

/-- Restricting a reciprocal sum to multiples costs the reciprocal of the modulus
times the unrestricted harmonic sum. -/
private theorem reciprocal_multiples_le {d N : ℕ} (hd : 0 < d) :
    (∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ d ∣ k), (k : ℝ)⁻¹) ≤
      (d : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
  rw [sum_multiples_eq_quotient hd, Finset.mul_sum]
  simp only [Nat.cast_mul, mul_inv_rev, mul_comm (d : ℝ)⁻¹]
  exact
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self N d))
      (fun _ _ _ ↦
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _)))

/-- The reciprocal-weighted second moment of reciprocal divisor sums costs one
harmonic factor. Expand the square and sum first over multiples of the least common multiple. -/
theorem reciprocal_divisor_square_le {N : ℕ} (hN : 0 < N) :
    (∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ * (∑ d ∈ k.divisors, (d : ℝ)⁻¹) ^ 2) ≤
      8 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
  let S := Finset.Icc 1 N
  let f (k : ℕ) := (k : ℝ)⁻¹
  let H := ∑ k ∈ S, f k
  have hf (k : ℕ) : 0 ≤ f k := inv_nonneg.mpr (Nat.cast_nonneg k)
  have hH : 0 ≤ H := Finset.sum_nonneg fun k _ ↦ hf k
  have hD (k : ℕ) (hk : k ∈ S) : k.divisors = S.filter (fun d ↦ d ∣ k) := by
    obtain ⟨hk₁, hkN⟩ := Finset.mem_Icc.mp hk
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact
      ⟨fun hd ↦
        ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd.1 hk₁, (Nat.le_of_dvd hk₁ hd.1).trans hkN⟩,
          hd.1⟩,
        fun hd ↦ ⟨hd.2, Nat.ne_of_gt (show 0 < k from hk₁)⟩⟩
  have hexpand (k : ℕ) (hk : k ∈ S) :
    f k * (∑ d ∈ k.divisors, f d) ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S, if a.lcm b ∣ k then f a * f b * f k else 0 := by
    rw [hD k hk, Finset.sum_filter, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases ha : a ∣ k <;> by_cases hb : b ∣ k <;>
      simp only [Nat.lcm_dvd_iff, ha, hb, and_self, and_false, false_and, ite_true, ite_false,
        mul_zero, zero_mul, mul_comm (f k)]
  calc
    _ = ∑ k ∈ S, ∑ a ∈ S, ∑ b ∈ S, if a.lcm b ∣ k then f a * f b * f k else 0 :=
      Finset.sum_congr rfl hexpand
    _ = ∑ a ∈ S, ∑ b ∈ S, ∑ k ∈ S, if a.lcm b ∣ k then f a * f b * f k else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, (f a * f b / (a.lcm b : ℝ)) * H := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      rw [← Finset.sum_filter, ← Finset.mul_sum, div_eq_mul_inv, mul_assoc (f a * f b)]
      exact
        mul_le_mul_of_nonneg_left
          (reciprocal_multiples_le (N := N)
            (Nat.lcm_pos (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1))
          (mul_nonneg (hf a) (hf b))
    _ ≤ _ := by
      simp_rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (reciprocal_weighted_lcm_le N hN) hH

/-- The reciprocal divisor mass in the cumulative totient-ratio bound
is at most four. Expand the divisor count, then enlarge the positive
pair sum to a rectangle and use the inverse-square harmonic bound. -/
theorem squarefree_recip_totient_mass_le (X : ℕ) :
    ∑ d ∈ (Finset.Icc 1 X).filter Squarefree, 1 / ((d : ℝ) * (d.totient : ℝ)) ≤ 4 := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · rw [Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.filter_empty, Finset.sum_empty]
    norm_num only
  let S := Finset.Icc 1 X
  let f (d : ℕ) : ℝ := 1 / (d : ℝ) ^ 2
  have hD (n : ℕ) (hn : n ∈ S) : S.filter (fun d ↦ d ∣ n) = n.divisors := by
    obtain ⟨hn₀, hnX⟩ := Finset.mem_Icc.mp hn
    ext d
    constructor
    · intro hd
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, ne_of_gt (zero_lt_one.trans_le hn₀)⟩
    · intro hd
      have hd' := Nat.dvd_of_mem_divisors hd
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd hn₀ hd').trans hnX⟩, hd'⟩
  have hf (n : ℕ) : 0 ≤ f n := div_nonneg zero_le_one (sq_nonneg _)
  have hb : ∑ n ∈ S, (n.divisors.card : ℝ) / (n : ℝ) ^ 2 ≤ (∑ m ∈ S, f m) ^ 2 := by
    calc
      _ = ∑ n ∈ S, ∑ d ∈ S.filter (fun d ↦ d ∣ n), f n := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [hD n hn, Finset.sum_const, nsmul_eq_mul]
        exact (mul_one_div _ _).symm
      _ = ∑ d ∈ S, ∑ n ∈ S.filter (fun n ↦ d ∣ n), f n := by
        simp only [Finset.sum_filter]
        exact Finset.sum_comm
      _ ≤ ∑ d ∈ S, ∑ m ∈ S, f d * f m := by
        apply Finset.sum_le_sum
        intro d hd
        have hd₀ := (Finset.mem_Icc.mp hd).1
        rw [sum_multiples_eq_quotient hd₀]
        have he (m : ℕ) : f (d * m) = f d * f m := by
          dsimp only [f]
          rw [Nat.cast_mul, mul_pow, one_div_mul_one_div]
        simp only [he]
        exact
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self _ _))
            (fun m _ _ ↦ mul_nonneg (hf d) (hf m))
      _ = _ := by
        rw [pow_two, Finset.sum_mul]; simp only [Finset.mul_sum]
  have hs : ∑ m ∈ S, f m ≤ 2 := by
    simpa only [S, f, one_div] using reciprocalSquareSum_Icc_le_two X hX
  have hs₀ : 0 ≤ ∑ m ∈ S, f m := Finset.sum_nonneg (fun m _ ↦ hf m)
  calc
    _ ≤ ∑ d ∈ S.filter Squarefree, (d.divisors.card : ℝ) / (d : ℝ) ^ 2 :=
      Finset.sum_le_sum (fun _ hd ↦ inv_mul_totient_le_divisors (Finset.mem_filter.mp hd).2)
    _ ≤ ∑ d ∈ S, (d.divisors.card : ℝ) / (d : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    _ ≤ _ := hb.trans (((sq_le_sq₀ hs₀ (by norm_num only)).mpr hs).trans_eq (by norm_num only))

/-- The cumulative squarefree totient ratio grows at most linearly. -/
theorem sum_squarefree_totient_ratio_le_four (X : ℕ) :
    ∑ n ∈ (Finset.Icc 1 X).filter Squarefree, (n : ℝ) / (n.totient : ℝ) ≤ 4 * X := by
  exact
    (sum_squarefree_totient_ratio_le X).trans
      ((mul_le_mul_of_nonneg_left (squarefree_recip_totient_mass_le X) (Nat.cast_nonneg X)).trans_eq
        (mul_comm _ _))

/-- A dyadic interval of squarefree integers has reciprocal-totient
mass at most eight. Use the lower endpoint to divide the cumulative
bound on the totient ratio at the upper endpoint. -/
theorem squarefree_inv_totient_dyadic_le {U : ℕ} (hU : 0 < U) :
    ∑ d ∈ (Finset.Ioc U (2 * U)).filter Squarefree, 1 / (d.totient : ℝ) ≤ 8 := by
  let S := (Finset.Ioc U (2 * U)).filter Squarefree
  let T := (Finset.Icc 1 (2 * U)).filter Squarefree
  have hU₀ : (0 : ℝ) < U := Nat.cast_pos.mpr hU
  have hsub : S ⊆ T := by
    intro d hd
    obtain ⟨hi, hs⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdU, hd₂⟩ := Finset.mem_Ioc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hU.trans hdU, hd₂⟩, hs⟩
  have h := sum_squarefree_totient_ratio_le_four (2 * U)
  calc
    _ ≤ ∑ d ∈ S, ((d : ℝ) / (d.totient : ℝ)) / U := by
      apply Finset.sum_le_sum
      intro d hd
      have hdU : (U : ℝ) ≤ d := Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1.le
      rw [div_div, mul_comm (d.totient : ℝ), ← div_div]
      exact div_le_div_of_nonneg_right ((one_le_div hU₀).mpr hdU) (Nat.cast_nonneg _)
    _ ≤ ∑ d ∈ T, ((d : ℝ) / (d.totient : ℝ)) / U :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun d _ _ ↦ div_nonneg (div_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg _)) hU₀.le)
    _ ≤ _ := by
      rw [← Finset.sum_div]
      refine (div_le_div_of_nonneg_right h hU₀.le).trans_eq ?_
      rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt hU₀)]
      norm_num only

/-- The first `J` dyadic intervals above a positive cutoff have
reciprocal-totient mass at most `8J`. -/
theorem squarefree_inv_totient_blocks_le {U : ℕ} (hU : 0 < U) (J : ℕ) :
    ∑ d ∈ (Finset.Ioc U (2 ^ J * U)).filter Squarefree, 1 / (d.totient : ℝ) ≤ 8 * J := by
  induction J with
  | zero =>
    rw [pow_zero, one_mul, Finset.Ioc_eq_empty (lt_irrefl U), Finset.filter_empty, Finset.sum_empty,
      Nat.cast_zero, mul_zero]
  | succ J ih =>
    let M := 2 ^ J * U
    have hM : 0 < M := Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) _) hU
    have hUM : U ≤ M := Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < (2 : ℕ)) _)
    have hM₂ : M ≤ 2 * M := Nat.le_mul_of_pos_left _ (by decide)
    have he : 2 ^ (J + 1) * U = 2 * M := by rw [pow_succ', mul_assoc]
    rw [he]
    let S := (Finset.Ioc U (2 * M)).filter Squarefree
    have h₁ : S.filter (fun d ↦ d ≤ M) = (Finset.Ioc U M).filter Squarefree := by
      ext d
      simp only [S, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨fun h ↦ ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨⟨h.1.1, h.1.2.trans hM₂⟩, h.2⟩, h.1.2⟩⟩
    have h₂ : S.filter (fun d ↦ ¬d ≤ M) = (Finset.Ioc M (2 * M)).filter Squarefree := by
      ext d
      simp only [S, Finset.mem_filter, Finset.mem_Ioc, not_le]
      exact ⟨fun h ↦ ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩, fun h ↦ ⟨⟨⟨hUM.trans_lt h.1.1, h.1.2⟩, h.2⟩, h.1.1⟩⟩
    rw [← Finset.sum_filter_add_sum_filter_not S (fun d ↦ d ≤ M), h₁, h₂, Nat.cast_succ]
    linarith only [ih, squarefree_inv_totient_dyadic_le hM]

/-- The reciprocal-totient mass of squarefree integers in `(U,V]` is
at most eight times one plus the binary logarithm of `V/U`. Cover the
interval by dyadic blocks, using the natural logarithm index of `V/U`. -/
theorem squarefree_inv_totient_interval_le {U V : ℕ} (hU : 0 < U) (hUV : U ≤ V) :
    ∑ d ∈ (Finset.Ioc U V).filter Squarefree, 1 / (d.totient : ℝ) ≤
      8 * (1 + Real.log ((V : ℝ) / U) / Real.log 2) := by
  let m := V / U
  let j := Nat.log 2 m
  have hm : 0 < m := Nat.div_pos hUV hU
  have hV : V ≤ 2 ^ (j + 1) * U :=
    ((Nat.div_lt_iff_lt_mul hU).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m)).le
  have hsub :
    (Finset.Ioc U V).filter Squarefree ⊆ (Finset.Ioc U (2 ^ (j + 1) * U)).filter Squarefree :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hV)
  have hpow : (2 : ℝ) ^ j ≤ (V : ℝ) / U := by
    have h := Nat.pow_log_le_self 2 (ne_of_gt hm)
    have h' : (2 : ℝ) ^ j ≤ (m : ℝ) := by exact_mod_cast h
    exact h'.trans Nat.cast_div_le
  have hl := Real.log_le_log (pow_pos (by norm_num only : (0 : ℝ) < 2) _) hpow
  rw [Real.log_pow] at hl
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num only)
  have hj : (j : ℝ) ≤ Real.log ((V : ℝ) / U) / Real.log 2 := (le_div_iff₀ hlog).mpr hl
  calc
    _ ≤ _ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun d _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg d.totient))
    _ ≤ 8 * ((j + 1 : ℕ) : ℝ) := squarefree_inv_totient_blocks_le hU (j + 1)
    _ ≤ _ := by
      rw [Nat.cast_add, Nat.cast_one]; linarith only [hj]

/-- A two-cutoff coefficient is bounded in absolute value by the
logarithmic distance between the cutoffs. Below the smaller cutoff the
factor is constant; above it the remaining logarithm decreases. -/
theorem abs_grahamWeight_le {U V d : ℕ} (hU : 0 < U) (hUV : U ≤ V) (hd : 0 < d) (hdV : d ≤ V) :
    |grahamWeight U V d| ≤ Real.log ((V : ℝ) / U) := by
  have hUr : (0 : ℝ) < U := Nat.cast_pos.mpr hU
  have hdr : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hVr : (0 : ℝ) < V := hUr.trans_le (Nat.cast_le.mpr hUV)
  have hL := Real.log_nonneg ((one_le_div hUr).mpr (Nat.cast_le.mpr hUV))
  have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  by_cases hdU : d ≤ U
  · rw [grahamWeight_of_le hd hdU hUV, abs_mul, abs_of_nonneg hL]
    exact mul_le_of_le_one_left hL hμ
  · rw [grahamWeight, logMobiusWeight, logMobiusWeight, ite_eq_left hdV, ite_eq_right hdU, sub_zero,
      abs_mul, abs_of_nonneg (Real.log_nonneg ((one_le_div hdr).mpr (Nat.cast_le.mpr hdV)))]
    have h :=
      Real.log_le_log (div_pos hVr hdr)
        (div_le_div_of_nonneg_left hVr.le hUr (Nat.cast_le.mpr (le_of_not_ge hdU)))
    exact
      (mul_le_of_le_one_left (Real.log_nonneg ((one_le_div hdr).mpr (Nat.cast_le.mpr hdV)))
            hμ).trans
        h

/-- The full reciprocal-totient mass through `V` follows from the interval
bound by separating the single contribution at one. -/
theorem squarefree_inv_totient_prefix_le {V : ℕ} (hV : 0 < V) :
    ∑ d ∈ (Finset.Icc 1 V).filter Squarefree, 1 / (d.totient : ℝ) ≤
      9 + 8 * Real.log V / Real.log 2 := by
  have he : (Finset.Icc 1 V).filter Squarefree = insert 1 ((Finset.Ioc 1 V).filter Squarefree) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdI, hsf⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd₁, hdV⟩ := Finset.mem_Icc.mp hdI
      rcases eq_or_lt_of_le hd₁ with h | h
      · exact Finset.mem_insert.mpr (Or.inl h.symm)
      · exact
          Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h, hdV⟩, hsf⟩))
    · intro hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hV⟩, squarefree_one⟩
      · obtain ⟨hdi, hsf⟩ := Finset.mem_filter.mp hd
        obtain ⟨hd₁, hdV⟩ := Finset.mem_Ioc.mp hdi
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd₁.le, hdV⟩, hsf⟩
  have h₁ : 1 ∉ (Finset.Ioc 1 V).filter Squarefree := fun h ↦
    (lt_irrefl 1) (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).1
  rw [he, Finset.sum_insert h₁, Nat.totient_one, Nat.cast_one, div_one]
  have hb := squarefree_inv_totient_interval_le (U := 1) zero_lt_one hV
  rw [Nat.cast_one, div_one] at hb
  rw [mul_div_assoc]
  linarith only [hb]

/-- The sum of absolute Graham coefficients is at most the larger
cutoff. Each coefficient is at most `log(V/d)` in absolute value,
and their sum is bounded using the logarithm of the factorial. -/
theorem graham_abs_mass_le {U V : ℕ} (hU : 0 < U) (hUV : U ≤ V) :
    ∑ d ∈ Finset.Icc 1 V, |grahamWeight U V d| ≤ (V : ℝ) := by
  have hV : 0 < V := hU.trans_le hUV
  have hVr : (0 : ℝ) < V := Nat.cast_pos.mpr hV
  have hUr : (0 : ℝ) < U := Nat.cast_pos.mpr hU
  have hn (d : ℕ) (hd : d ∈ Finset.Icc 1 V) : |grahamWeight U V d| ≤ Real.log ((V : ℝ) / d) := by
    obtain ⟨hd₀, hdV⟩ := Finset.mem_Icc.mp hd
    have hdr : (0 : ℝ) < d := Nat.cast_pos.mpr hd₀
    by_cases hdU : d ≤ U
    · exact
        (abs_grahamWeight_le hU hUV hd₀ hdV).trans
          (Real.log_le_log (div_pos hVr hUr)
            (div_le_div_of_nonneg_left hVr.le hdr (Nat.cast_le.mpr hdU)))
    · rw [grahamWeight, logMobiusWeight, logMobiusWeight, ite_eq_left hdV, ite_eq_right hdU,
        sub_zero, abs_mul]
      have hl := Real.log_nonneg ((one_le_div hdr).mpr (Nat.cast_le.mpr hdV))
      rw [abs_of_nonneg hl]
      apply mul_le_of_le_one_left hl
      rw [← Int.cast_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  have he :
    (∑ d ∈ Finset.Icc 1 V, Real.log ((V : ℝ) / d)) =
      (V : ℝ) * Real.log V - Real.log (Nat.factorial V) := by
    have hs : Finset.Icc 1 V = Finset.Ioc 0 V := by
      ext d; exact Iff.rfl
    calc
      _ = ∑ d ∈ Finset.Icc 1 V, (Real.log V - Real.log d) := by
        apply Finset.sum_congr rfl
        intro d hd
        exact Real.log_div (ne_of_gt hVr) (ne_of_gt (Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1))
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
          Nat.add_sub_cancel, hs, Real.sum_log_eq_log_factorial]
  exact (Finset.sum_le_sum hn).trans (he.trans_le (by linarith only [log_factorial_ge hV]))

/-- An unconditional Graham mean-square bound with explicit dependence on
the logarithmic interval length. The main term uses the full reciprocal
totient prefix and the floor error uses the absolute coefficient bound. -/
theorem graham_mean_square_log_le {U V : ℕ} (hU : 0 < U) (hUV : U ≤ V) (X : ℕ) :
    (∑ n ∈ Finset.Ioc 0 X, (∑ d ∈ n.divisors, grahamWeight U V d) ^ 2) ≤
      100 * (X : ℝ) * (9 + 8 * Real.log V / Real.log 2) + (V : ℝ) ^ 2 := by
  have ha :=
    (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg V)).mpr
      (graham_abs_mass_le hU hUV)
  have hφ :=
    mul_le_mul_of_nonneg_left (squarefree_inv_totient_prefix_le (hU.trans_le hUV))
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 100) (Nat.cast_nonneg X))
  have h := graham_mean_square_coarse hUV X
  have he (k : ℕ) : (100 : ℝ) / k.totient = 100 * (1 / (k.totient : ℝ)) := by rw [mul_one_div]
  simp only [he, ← Finset.mul_sum] at h
  nlinarith only [h, ha, hφ]

/-- When the logarithmic separation is at least half the logarithm
of the larger cutoff, and the summation length absorbs the floor error,
the normalised mean square is bounded by a constant times `X/L`. -/
theorem graham_normalized_mean_square_le {U V X : ℕ} (hU : 0 < U) (hUV : U ≤ V)
    (hL : 1 ≤ Real.log ((V : ℝ) / U)) (hsep : Real.log V ≤ 2 * Real.log ((V : ℝ) / U))
    (hX : (V : ℝ) ^ 2 ≤ (X : ℝ) * Real.log ((V : ℝ) / U)) :
    let L := Real.log ((V : ℝ) / U)
    (∑ n ∈ Finset.Ioc 0 X, ((∑ d ∈ n.divisors, grahamWeight U V d) / L) ^ 2) ≤
      (100 * (9 + 16 / Real.log 2) + 1) * ((X : ℝ) / L) := by
  dsimp only
  let L := Real.log ((V : ℝ) / U)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num only)
  have hbase := graham_mean_square_log_le hU hUV X
  have hlog : 9 + 8 * Real.log V / Real.log 2 ≤ (9 + 16 / Real.log 2) * L := by
    have h :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsep (by norm_num only : (0 : ℝ) ≤ 8))
        h₂.le
    change 8 * Real.log V / Real.log 2 ≤ 8 * (2 * L) / Real.log 2 at h
    simp only [div_eq_mul_inv] at h ⊢
    nlinarith only [h, hL]
  have hmain :=
    mul_le_mul_of_nonneg_left hlog
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 100) (Nat.cast_nonneg X))
  have hbound :
    (∑ n ∈ Finset.Ioc 0 X, (∑ d ∈ n.divisors, grahamWeight U V d) ^ 2) ≤
      (100 * (9 + 16 / Real.log 2) + 1) * ((X : ℝ) * L) := by
    nlinarith only [hbase, hmain, hX]
  change (∑ n ∈ Finset.Ioc 0 X, ((∑ d ∈ n.divisors, grahamWeight U V d) / L) ^ 2) ≤ _
  simp only [div_pow, ← Finset.sum_div]
  refine (div_le_div_of_nonneg_right hbound (sq_nonneg L)).trans_eq ?_
  change
    (100 * (9 + 16 / Real.log 2) + 1) * ((X : ℝ) * L) / L ^ 2 =
      (100 * (9 + 16 / Real.log 2) + 1) * ((X : ℝ) / L)
  rw [mul_div_assoc, pow_two, ← div_div, mul_div_cancel_right₀ _ (ne_of_gt hL₀)]

/-- The unrestricted logarithmic Möbius divisor sum equals von Mangoldt
for positive inputs, with a contribution of `log V` at one. -/
private theorem sum_logMobius_unrestricted {V n : ℕ} (hV₀ : 0 < V) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log ((V : ℝ) / d) =
      ArithmeticFunction.vonMangoldt n + (if n = 1 then Real.log V else 0) := by
  have hV : (0 : ℝ) < V := Nat.cast_pos.mpr hV₀
  calc
    _ =
        (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) * Real.log V -
          ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log d :=
      by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
      rw [Real.log_div (ne_of_gt hV) (ne_of_gt hd₀), mul_sub]
    _ = _ := by
      have hm := ArithmeticFunction.sum_moebius_mul_log_eq (n := n)
      simp only [ArithmeticFunction.log_apply] at hm
      rw [sum_moebius_divisor_real, hm, sub_neg_eq_add]
      by_cases h : n = 1
      · subst n
        rw [ite_eq_left rfl, show (1 : ArithmeticFunction ℝ) 1 = 1 by rfl, one_mul, add_comm]
      · rw [ite_eq_right h, ArithmeticFunction.one_apply_ne h, zero_mul, zero_add, add_zero]

/-- Up to its own cutoff, the divisor sum of the logarithmic Möbius
weight equals the von Mangoldt function, with a single contribution
`log V` at one. All divisors lie in the support. -/
theorem sum_logMobiusWeight_of_le {V n : ℕ} (hn : 0 < n) (hnV : n ≤ V) :
    ∑ d ∈ n.divisors, logMobiusWeight V d =
      ArithmeticFunction.vonMangoldt n + (if n = 1 then Real.log V else 0) := by
  rw [← sum_logMobius_unrestricted (hn.trans_le hnV)]
  apply Finset.sum_congr rfl
  intro d hd
  rw [logMobiusWeight, ite_eq_left ((Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)).trans hnV)]

/-- The truncated logarithmic Möbius divisor sum equals the full sum
plus an explicit sum over complementary divisors of the omitted terms.
A large omitted divisor corresponds to a small complementary divisor. -/
theorem sum_logMobiusWeight_switch {V n : ℕ} (hV : 0 < V) :
    ∑ d ∈ n.divisors, logMobiusWeight V d =
      ArithmeticFunction.vonMangoldt n + (if n = 1 then Real.log V else 0) +
        ∑ d ∈ n.divisors.filter (fun d ↦ V < n / d),
          (ArithmeticFunction.moebius (n / d) : ℝ) * Real.log (((n / d : ℕ) : ℝ) / V) := by
  let f (d : ℕ) := (ArithmeticFunction.moebius d : ℝ) * Real.log ((V : ℝ) / d)
  have hs := Finset.sum_filter_add_sum_filter_not n.divisors (fun d ↦ d ≤ V) f
  have htail :
    ∑ d ∈ n.divisors.filter (fun d ↦ ¬d ≤ V), f d =
      -(∑ d ∈ n.divisors.filter (fun d ↦ V < n / d),
          (ArithmeticFunction.moebius (n / d) : ℝ) * Real.log (((n / d : ℕ) : ℝ) / V)) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_filter, Finset.sum_filter]
    rw [← Nat.sum_div_divisors n (fun d ↦ if ¬d ≤ V then f d else 0)]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : V < n / d
    · rw [ite_eq_left (not_le_of_gt h), ite_eq_left h]
      dsimp only [f]
      have hVr : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hV)
      have hd' : ((n / d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hV.trans h))
      rw [Real.log_div hVr hd', Real.log_div hd' hVr]
      ring
    · rw [ite_eq_right (not_not_intro (le_of_not_gt h)), ite_eq_right h]
  rw [htail, sum_logMobius_unrestricted hV] at hs
  rw [← sub_eq_add_neg, sub_eq_iff_eq_add] at hs
  rw [← hs, Finset.sum_filter]
  rfl

/-- For a positive cutoff and an index strictly above it but at most twice as large,
only the divisor one contributes to the complementary sum. -/
theorem sum_logMobiusWeight_of_le_twice {V n : ℕ} (hV : 0 < V) (hlo : V < n) (hhi : n ≤ 2 * V) :
    ∑ d ∈ n.divisors, logMobiusWeight V d =
      ArithmeticFunction.vonMangoldt n +
        (ArithmeticFunction.moebius n : ℝ) * Real.log ((n : ℝ) / V) := by
  have hn := hV.trans hlo
  have hne : n ≠ 1 := ne_of_gt (lt_of_le_of_lt hV hlo)
  rw [sum_logMobiusWeight_switch hV, ite_eq_right hne, add_zero, Finset.sum_eq_single 1,
    Nat.div_one]
  · intro d hd hne'
    obtain ⟨hd, hdiv⟩ := Finset.mem_filter.mp hd
    have htwo : 2 ≤ d := lt_of_le_of_ne (Nat.pos_of_mem_divisors hd) (Ne.symm hne')
    have hlt :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hdiv (Nat.pos_of_mem_divisors hd))
        (Nat.div_mul_le_self n d)
    exact (not_lt_of_ge (hhi.trans ((Nat.mul_comm V 2) ▸ Nat.mul_le_mul_left V htwo)) hlt).elim
  · intro h
    exact (h (Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hn.ne', by rwa [Nat.div_one]⟩)).elim

/-- The weight truncated at one vanishes, since its only positive
supported index has logarithm zero. -/
private theorem logMobiusWeight_one (d : ℕ) (hd : 0 < d) : logMobiusWeight 1 d = 0 := by
  by_cases h : d ≤ 1
  · have he : d = 1 := le_antisymm h hd
    subst d
    simp only [logMobiusWeight, le_refl, ite_true, Nat.cast_one, div_one, Real.log_one, mul_zero]
  · rw [logMobiusWeight, ite_eq_right h]

/-- When the summation length is at most the larger cutoff, replace that
divisor weight by von Mangoldt and one explicit isolated term. The
rounding error is then controlled by the smaller cutoff squared. -/
theorem graham_mean_square_short_le {U V X : ℕ} (hU : 0 < U) (hX : 0 < X) (hXV : X ≤ V) :
    (∑ n ∈ Finset.Ioc 0 X, (∑ d ∈ n.divisors, grahamWeight U V d) ^ 2) ≤
      2 *
        ((Real.log V) ^ 2 + (Real.log 4 + 4) * (X : ℝ) * Real.log X +
          100 * (X : ℝ) * (9 + 8 * Real.log U / Real.log 2) +
          (U : ℝ) ^ 2) := by
  let S := Finset.Ioc 0 X
  let A (n : ℕ) := ∑ d ∈ n.divisors, logMobiusWeight V d
  let B (n : ℕ) := ∑ d ∈ n.divisors, logMobiusWeight U d
  have hB := graham_mean_square_log_le (U := 1) zero_lt_one hU X
  have hb (n : ℕ) : ∑ d ∈ n.divisors, grahamWeight 1 U d = B n := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [grahamWeight, logMobiusWeight_one d (Nat.pos_of_mem_divisors hd), sub_zero]
  simp only [hb] at hB
  have ha (n : ℕ) (hn : n ∈ S) :
    A n ^ 2 = ArithmeticFunction.vonMangoldt n ^ 2 + (if n = 1 then (Real.log V) ^ 2 else 0) := by
    dsimp only [A]
    rw [sum_logMobiusWeight_of_le (Finset.mem_Ioc.mp hn).1 ((Finset.mem_Ioc.mp hn).2.trans hXV)]
    by_cases h : n = 1
    · subst n
      simp only [ite_true, ArithmeticFunction.vonMangoldt_apply_one, zero_add,
        zero_pow (by decide : (2 : ℕ) ≠ 0)]
    · simp only [h, ite_false, add_zero]
  have hA : ∑ n ∈ S, A n ^ 2 ≤ (Real.log V) ^ 2 + (Real.log 4 + 4) * (X : ℝ) * Real.log X := by
    have h₁ : (1 : ℕ) ∈ S := Finset.mem_Ioc.mpr ⟨zero_lt_one, hX⟩
    have hs : ∑ n ∈ S, (if n = 1 then (Real.log V) ^ 2 else 0) = (Real.log V) ^ 2 := by
      rw [Finset.sum_eq_single 1, ite_eq_left rfl]
      · intro n _ hn
        rw [ite_eq_right hn]
      · exact fun h ↦ (h h₁).elim
    have hψ :
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ^ 2 ≤
        ((Real.log 4 + 4) * (X : ℝ)) * Real.log X := by
      calc
        _ ≤ ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * Real.log X := by
          apply Finset.sum_le_sum
          intro n hn
          have hlog :=
            Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1)
              (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2)
          rw [pow_two]
          exact
            mul_le_mul_of_nonneg_left (ArithmeticFunction.vonMangoldt_le_log.trans hlog)
              ArithmeticFunction.vonMangoldt_nonneg
        _ = Chebyshev.psi X * Real.log X := by
          rw [← Finset.sum_mul, Chebyshev.psi, Nat.floor_natCast]
        _ ≤ _ :=
          mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg X))
            (Real.log_nonneg (by exact_mod_cast hX : (1 : ℝ) ≤ X))
    rw [Finset.sum_congr rfl ha, Finset.sum_add_distrib, hs]
    linarith only [hψ]
  have hsum :
    ∑ n ∈ S, (∑ d ∈ n.divisors, grahamWeight U V d) ^ 2 ≤ ∑ n ∈ S, (2 * A n ^ 2 + 2 * B n ^ 2) := by
    apply Finset.sum_le_sum
    intro n _
    simp only [grahamWeight, Finset.sum_sub_distrib]
    change (A n - B n) ^ 2 ≤ _
    nlinarith only [sq_nonneg (A n + B n)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith only [hsum, hA, hB]

/-- Up to twice a positive cutoff, doubling it changes each divisor sum by at most
the logarithm of two, including the isolated term at one. -/
private theorem abs_cutoff_double_sub_le {V n : ℕ} (hV : 0 < V) (hn : 0 < n) (hhi : n ≤ 2 * V) :
    |(∑ d ∈ n.divisors, logMobiusWeight V d) - ∑ d ∈ n.divisors, logMobiusWeight (2 * V) d| ≤
      Real.log 2 := by
  rw [sum_logMobiusWeight_of_le hn hhi]
  have hp := Nat.cast_pos (α := ℝ).mpr hV
  have htwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 2)
  by_cases h : n ≤ V
  · rw [sum_logMobiusWeight_of_le hn h]
    by_cases he : n = 1
    · simp only [he, ite_true, Nat.cast_mul, Nat.cast_ofNat,
        Real.log_mul (by norm_num only : (2 : ℝ) ≠ 0) hp.ne']
      rw [show
          ArithmeticFunction.vonMangoldt 1 + Real.log V -
              (ArithmeticFunction.vonMangoldt 1 + (Real.log 2 + Real.log V)) =
            -Real.log 2
          by ring,
        abs_neg, abs_of_nonneg htwo]
    · simp only [he, ite_false, sub_self, abs_zero]
      exact htwo
  · have hlo := lt_of_not_ge h
    have he : n ≠ 1 := ne_of_gt (lt_of_le_of_lt hV hlo)
    rw [sum_logMobiusWeight_of_le_twice hV hlo hhi, ite_eq_right he, add_zero, add_sub_cancel_left,
      abs_mul]
    have hr : 1 ≤ (n : ℝ) / V := (one_le_div hp).mpr (Nat.cast_le.mpr hlo.le)
    rw [abs_of_nonneg (Real.log_nonneg hr)]
    have hm : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    exact
      (mul_le_of_le_one_left (Real.log_nonneg hr) hm).trans
        (Real.log_le_log (lt_of_lt_of_le zero_lt_one hr)
          ((div_le_iff₀ hp).mpr (by exact_mod_cast hhi)))

/-- For positive cutoffs and a length at most twice the upper cutoff, compare
with the short mean square at the doubled cutoff. Each correction costs at most
the square of the logarithm of two before applying the quadratic triangle bound. -/
theorem graham_mean_square_double_le {U V X : ℕ} (hU : 0 < U) (hV : 0 < V) (hX : 0 < X)
    (hhi : X ≤ 2 * V) :
    (∑ n ∈ Finset.Ioc 0 X, (∑ d ∈ n.divisors, grahamWeight U V d) ^ 2) ≤
      4 *
          ((Real.log (2 * V : ℕ)) ^ 2 + (Real.log 4 + 4) * (X : ℝ) * Real.log X +
            100 * (X : ℝ) * (9 + 8 * Real.log U / Real.log 2) +
            (U : ℝ) ^ 2) +
        2 * (X : ℝ) * (Real.log 2) ^ 2 := by
  let A (v n : ℕ) := ∑ d ∈ n.divisors, grahamWeight U v d
  have hs := graham_mean_square_short_le hU hX hhi
  have hsum :
    ∑ n ∈ Finset.Ioc 0 X, A V n ^ 2 ≤
      ∑ n ∈ Finset.Ioc 0 X, (2 * A (2 * V) n ^ 2 + 2 * (Real.log 2) ^ 2) := by
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hn₀, hnX⟩ := Finset.mem_Ioc.mp hn
    have hd := abs_cutoff_double_sub_le hV hn₀ (hnX.trans hhi)
    have he : |A V n - A (2 * V) n| ≤ Real.log 2 := by
      simpa only [A, grahamWeight, Finset.sum_sub_distrib, sub_sub_sub_cancel_right] using hd
    have hsq := sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans he) |>.mpr he
    rw [sq_abs] at hsq
    nlinarith only [hsq, sq_nonneg (A V n - 2 * A (2 * V) n)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero,
    nsmul_eq_mul] at hsum
  change ∑ n ∈ Finset.Ioc 0 X, A (2 * V) n ^ 2 ≤ _ at hs
  change ∑ n ∈ Finset.Ioc 0 X, A V n ^ 2 ≤ _
  linarith only [hs, hsum]

/-- The reciprocal lcm mass of divisors up to a common cutoff is at most the
cube of their harmonic sum. This controls the second moment of divisor counts
after switching to complementary divisors. -/
theorem reciprocal_lcm_mass_le (D : ℕ) :
    (∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, 1 / (Nat.lcm d e : ℝ)) ≤
      (∑ j ∈ Finset.Icc 1 D, 1 / (j : ℝ)) ^ 3 := by
  let H := ∑ j ∈ Finset.Icc 1 D, 1 / (j : ℝ)
  have h := lcm_quadratic_eq_totient D (fun _ ↦ 1)
  simp only [one_mul] at h
  rw [h]
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 D, (1 / (k : ℝ)) * H ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hk₀ := (Finset.mem_Icc.mp hk).1
      have hp := Nat.cast_pos (α := ℝ).mpr hk₀
      have hs :
        (∑ d ∈ (Finset.Icc 1 D).filter (fun d ↦ k ∣ d), 1 / (d : ℝ)) ≤ (1 / (k : ℝ)) * H := by
        dsimp only [H]
        rw [sum_multiples_eq_quotient hk₀, Finset.mul_sum]
        simp only [Nat.cast_mul, one_div, mul_inv_rev, mul_comm (k : ℝ)⁻¹]
        exact
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self D k))
            (fun j _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg j)) (inv_nonneg.mpr hp.le))
      have hsq :=
        (sq_le_sq₀ (Finset.sum_nonneg (fun j _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg j)))
              ((Finset.sum_nonneg (fun j _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg j))).trans
                hs)).mpr
          hs
      calc
        _ ≤ (k : ℝ) * ((1 / (k : ℝ)) * H) ^ 2 :=
          mul_le_mul (Nat.cast_le.mpr (Nat.totient_le k)) hsq (sq_nonneg _) hp.le
        _ = _ := by
          rw [mul_pow, sq (1 / (k : ℝ)), ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hp.ne',
            one_mul]
    _ = _ := by
      rw [← Finset.sum_mul]; change H * H ^ 2 = H ^ 3; ring

/-- For indices up to `X`, the sum of the squared counts of divisors at most
`D` is bounded by `X` times the cube of the harmonic sum up to `D`. -/
theorem short_divisor_count_square_le (X D : ℕ) :
    (∑ n ∈ Finset.Ioc 0 X, (((Finset.Icc 1 D).filter (fun d ↦ d ∣ n)).card : ℝ) ^ 2) ≤
      (X : ℝ) * (∑ j ∈ Finset.Icc 1 D, 1 / (j : ℝ)) ^ 3 := by
  have h := divisor_weight_bilinear X (Finset.Icc 1 D) (Finset.Icc 1 D) (fun _ ↦ 1) (fun _ ↦ 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← sq, one_pow] at h
  rw [h]
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, (X : ℝ) * (1 / (Nat.lcm d e : ℝ)) := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro e he
      rw [mul_one_div]
      exact Nat.cast_div_le (α := ℝ)
    _ = (X : ℝ) * (∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, 1 / (Nat.lcm d e : ℝ)) := by
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_lcm_mass_le D) (Nat.cast_nonneg X)

/-- For indices up to `X ≥ V > 0`, each omitted divisor contributes at most
`log (X / V)` and its complement is at most the integer quotient `X / V`. -/
private theorem abs_cutoff_remainder_le {V X n : ℕ} (hV : 0 < V) (hVX : V ≤ X) (hn : n ≤ X) :
    |(∑ d ∈ n.divisors, logMobiusWeight V d) -
          (ArithmeticFunction.vonMangoldt n + (if n = 1 then Real.log V else 0))| ≤
      (((Finset.Icc 1 (X / V)).filter (fun d ↦ d ∣ n)).card : ℝ) * Real.log ((X : ℝ) / V) := by
  let S := n.divisors.filter (fun d ↦ V < n / d)
  have hp := Nat.cast_pos (α := ℝ).mpr hV
  have hlog := Real.log_nonneg ((one_le_div hp).mpr (Nat.cast_le.mpr hVX))
  have hsub : S ⊆ (Finset.Icc 1 (X / V)).filter (fun d ↦ d ∣ n) := by
    intro d hd
    obtain ⟨hd, hv⟩ := Finset.mem_filter.mp hd
    have hb := (Nat.mul_le_mul_right d hv.le).trans ((Nat.div_mul_le_self n d).trans hn)
    exact
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr
            ⟨Nat.pos_of_mem_divisors hd, (Nat.le_div_iff_mul_le hV).mpr ((Nat.mul_comm d V) ▸ hb)⟩,
          (Nat.mem_divisors.mp hd).1⟩
  rw [sum_logMobiusWeight_switch hV, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ S, Real.log ((X : ℝ) / V) := by
      apply Finset.sum_le_sum
      intro d hd
      have hv := (Finset.mem_filter.mp hd).2
      have hr : 1 ≤ ((n / d : ℕ) : ℝ) / V := (one_le_div hp).mpr (Nat.cast_le.mpr hv.le)
      have hm : |(ArithmeticFunction.moebius (n / d) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n / d)
      rw [abs_mul, abs_of_nonneg (Real.log_nonneg hr)]
      exact
        (mul_le_of_le_one_left (Real.log_nonneg hr) hm).trans
          (Real.log_le_log (zero_lt_one.trans_le hr)
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr ((Nat.div_le_self n d).trans hn)) hp.le))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hlog

/-- The mean square error of replacing the truncated divisor sum by its
unrestricted value is controlled by the harmonic sum over complementary indices. -/
theorem cutoff_remainder_square_le {V X : ℕ} (hV : 0 < V) (hVX : V ≤ X) :
    (∑ n ∈ Finset.Ioc 0 X,
        ((∑ d ∈ n.divisors, logMobiusWeight V d) -
            (ArithmeticFunction.vonMangoldt n + (if n = 1 then Real.log V else 0))) ^
          2) ≤
      ((X : ℝ) * (∑ j ∈ Finset.Icc 1 (X / V), 1 / (j : ℝ)) ^ 3) * (Real.log ((X : ℝ) / V)) ^ 2 := by
  let C (n : ℕ) := (((Finset.Icc 1 (X / V)).filter (fun d ↦ d ∣ n)).card : ℝ)
  let L := Real.log ((X : ℝ) / V)
  calc
    _ ≤ ∑ n ∈ Finset.Ioc 0 X, C n ^ 2 * L ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      have h := abs_cutoff_remainder_le hV hVX (Finset.mem_Ioc.mp hn).2
      have hs := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h)).mpr h
      simpa only [sq_abs, mul_pow, C, L] using hs
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (short_divisor_count_square_le X (X / V)) (sq_nonneg L)

/-- A bound for the upper-cutoff remainder transfers to the Graham mean square
by comparison with the full cutoff at the summation length. -/
theorem graham_mean_square_of_remainder {U V X : ℕ} (hU : 0 < U) (hUV : U ≤ V) (hVX : V ≤ X) {B : ℝ}
    (hr :
      (∑ n ∈ Finset.Icc 1 X,
          ((∑ d ∈ n.divisors, logMobiusWeight V d) -
              (ArithmeticFunction.vonMangoldt n + (if n = 1 then Real.log V else 0))) ^
            2) ≤
        B) :
    (∑ n ∈ Finset.Ioc 0 X, (∑ d ∈ n.divisors, grahamWeight U V d) ^ 2) ≤
      4 *
          ((Real.log X) ^ 2 + (Real.log 4 + 4) * (X : ℝ) * Real.log X +
            100 * (X : ℝ) * (9 + 8 * Real.log U / Real.log 2) +
            (U : ℝ) ^ 2) +
        2 * B := by
  let A (v n : ℕ) := ∑ d ∈ n.divisors, grahamWeight U v d
  let R (n : ℕ) :=
    (∑ d ∈ n.divisors, logMobiusWeight V d) -
      (ArithmeticFunction.vonMangoldt n + (if n = 1 then Real.log V else 0))
  have hV := hU.trans_le hUV
  have hX := hV.trans_le hVX
  have hs := graham_mean_square_short_le (V := X) hU hX le_rfl
  have hsum :
    ∑ n ∈ Finset.Ioc 0 X, A V n ^ 2 ≤ ∑ n ∈ Finset.Ioc 0 X, (2 * A X n ^ 2 + 2 * R n ^ 2) := by
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hn₀, hnX⟩ := Finset.mem_Ioc.mp hn
    by_cases he : n = 1
    · subst n
      have ha (v : ℕ) (hv : 0 < v) : A v 1 = Real.log v - Real.log U := by
        simp only [A, grahamWeight, Finset.sum_sub_distrib,
          sum_logMobiusWeight_of_le zero_lt_one hv, sum_logMobiusWeight_of_le zero_lt_one hU,
          ite_true, ArithmeticFunction.vonMangoldt_apply_one, zero_add]
      rw [ha V hV, ha X hX]
      have huv := Real.log_le_log (Nat.cast_pos.mpr hU) (Nat.cast_le.mpr hUV)
      have hvx := Real.log_le_log (Nat.cast_pos.mpr hV) (Nat.cast_le.mpr hVX)
      have hb :=
        (sq_le_sq₀ (sub_nonneg.mpr huv) (sub_nonneg.mpr (huv.trans hvx))).mpr
          (sub_le_sub_right hvx (Real.log U))
      nlinarith only [hb, sq_nonneg (Real.log X - Real.log U), sq_nonneg (R 1)]
    · have ha : A V n = A X n + R n := by
        simp only [A, R, grahamWeight, Finset.sum_sub_distrib, sum_logMobiusWeight_of_le hn₀ hnX,
          he, ite_false, add_zero]
        ring
      rw [ha]
      nlinarith only [sq_nonneg (A X n - R n)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  change ∑ n ∈ Finset.Ioc 0 X, A X n ^ 2 ≤ _ at hs
  change ∑ n ∈ Finset.Ioc 0 X, R n ^ 2 ≤ _ at hr
  change ∑ n ∈ Finset.Ioc 0 X, A V n ^ 2 ≤ _
  linarith only [hsum, hs, hr]

/-- For ordered positive cutoffs below the summation length, compare the upper
cutoff with the length itself. The complementary divisor error contributes a
harmonic cube at the quotient of the length by the upper cutoff. -/
theorem graham_mean_square_switch_le {U V X : ℕ} (hU : 0 < U) (hUV : U ≤ V) (hVX : V ≤ X) :
    (∑ n ∈ Finset.Ioc 0 X, (∑ d ∈ n.divisors, grahamWeight U V d) ^ 2) ≤
      4 *
          ((Real.log X) ^ 2 + (Real.log 4 + 4) * (X : ℝ) * Real.log X +
            100 * (X : ℝ) * (9 + 8 * Real.log U / Real.log 2) +
            (U : ℝ) ^ 2) +
        2 * ((X : ℝ) * (∑ j ∈ Finset.Icc 1 (X / V), 1 / (j : ℝ)) ^ 3) *
          (Real.log ((X : ℝ) / V)) ^ 2 := by
  simpa only [mul_assoc] using
    graham_mean_square_of_remainder hU hUV hVX
      (cutoff_remainder_square_le (X := X) (hU.trans_le hUV) hVX)

/-- At a common multiple of two divisors, the product of the complementary
Möbius factors separates into a fixed signed coefficient and a square
supported on indices coprime to both reduced complements. -/
private theorem moebius_complement_pair (d e m : ℕ) :
    let l := Nat.lcm d e
    (ArithmeticFunction.moebius (l * m / d) : ℝ) * ArithmeticFunction.moebius (l * m / e) =
      if ((l / d) * (l / e)).Coprime m then
        (ArithmeticFunction.moebius (l / d) : ℝ) * ArithmeticFunction.moebius (l / e) *
          (ArithmeticFunction.moebius m : ℝ) ^ 2
      else 0 := by
  dsimp only
  rw [Nat.mul_comm (Nat.lcm d e) m, Nat.mul_div_assoc m (Nat.dvd_lcm_left d e),
    Nat.mul_div_assoc m (Nat.dvd_lcm_right d e), Nat.mul_comm m (Nat.lcm d e / d),
    Nat.mul_comm m (Nat.lcm d e / e), moebius_mul_filter_coprime, moebius_mul_filter_coprime]
  by_cases hd : (Nat.lcm d e / d).Coprime m
  · by_cases he : (Nat.lcm d e / e).Coprime m
    · rw [ite_eq_left hd, ite_eq_left he, ite_eq_left (Nat.coprime_mul_iff_left.mpr ⟨hd, he⟩),
        Int.cast_mul, Int.cast_mul]
      ring
    · rw [ite_eq_right he, ite_eq_right (fun h ↦ he (Nat.coprime_mul_iff_left.mp h).2),
        Int.cast_zero, mul_zero]
  · rw [ite_eq_right hd, ite_eq_right (fun h ↦ hd (Nat.coprime_mul_iff_left.mp h).1), Int.cast_zero,
      zero_mul]

/-- For two positive divisors, reindex their common multiples by their lcm
and extract the fixed Möbius sign. An arbitrary real weight retains the
logarithms and the cutoff indicators of a switched second moment. -/
theorem sum_complement_moebius_pair {d e : ℕ} (hd : 0 < d) (he : 0 < e) (X : ℕ) (w : ℕ → ℝ) :
    let l := Nat.lcm d e
    (∑ n ∈ (Finset.Icc 1 X).filter (fun n ↦ d ∣ n ∧ e ∣ n),
        (ArithmeticFunction.moebius (n / d) : ℝ) * ArithmeticFunction.moebius (n / e) * w n) =
      ((ArithmeticFunction.moebius (l / d) : ℝ) * ArithmeticFunction.moebius (l / e)) *
        ∑ m ∈ (Finset.Icc 1 (X / l)).filter (fun m ↦ ((l / d) * (l / e)).Coprime m),
          (ArithmeticFunction.moebius m : ℝ) ^ 2 * w (l * m) := by
  dsimp only
  simp only [← Nat.lcm_dvd_iff]
  rw [sum_multiples_eq_quotient (Nat.lcm_pos hd he), Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [moebius_complement_pair]
  split <;> simp only [mul_assoc, mul_zero, zero_mul]

/-- Expand the second moment of a weighted complementary Möbius sum over
divisors up to `D`. Each pair has a fixed signed coefficient and an inner
sum over squarefree indices up to the length divided by the lcm. -/
theorem complement_moebius_square_eq (D X : ℕ) (w : ℕ → ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 X,
        (∑ d ∈ (Finset.Icc 1 D).filter (fun d ↦ d ∣ n),
            (ArithmeticFunction.moebius (n / d) : ℝ) * w n d) ^
          2) =
      ∑ d ∈ Finset.Icc 1 D,
        ∑ e ∈ Finset.Icc 1 D,
          let l := Nat.lcm d e
          ((ArithmeticFunction.moebius (l / d) : ℝ) * ArithmeticFunction.moebius (l / e)) *
            ∑ m ∈ (Finset.Icc 1 (X / l)).filter (fun m ↦ ((l / d) * (l / e)).Coprime m),
              (ArithmeticFunction.moebius m : ℝ) ^ 2 * (w (l * m) d * w (l * m) e) := by
  let f (n d : ℕ) := if d ∣ n then (ArithmeticFunction.moebius (n / d) : ℝ) * w n d else 0
  have hp (d e : ℕ) (hd : 0 < d) (he : 0 < e) : ∑ n ∈ Finset.Icc 1 X, f n d * f n e = _ :=
    calc
      _ =
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n ↦ d ∣ n ∧ e ∣ n),
            (ArithmeticFunction.moebius (n / d) : ℝ) * ArithmeticFunction.moebius (n / e) *
              (w n d * w n e) :=
        by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        by_cases h : d ∣ n <;> by_cases k : e ∣ n <;>
          simp only [f, h, k, and_self, and_false, false_and, ite_true, ite_false, mul_zero,
            zero_mul]
        ring
      _ = _ := sum_complement_moebius_pair hd he X (fun n ↦ w n d * w n e)
  simp only [Finset.sum_filter, pow_two, Finset.sum_mul, Finset.mul_sum]
  change (∑ n ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, f n e * f n d) = _
  rw [Finset.sum_comm (s := Finset.Icc 1 X)]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_comm (s := Finset.Icc 1 X)]
  apply Finset.sum_congr rfl
  intro e he
  simp_rw [mul_comm (f _ e) (f _ d)]
  simpa only [Finset.sum_filter, Finset.mul_sum, pow_two] using
    hp d e (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he).1

/-- For a positive cutoff, the second moment of the exact truncation error is
a signed sum over pairs of complementary divisors up to the quotient `X / V`.
The inner weight vanishes unless both original divisors exceed the cutoff. -/
theorem cutoff_remainder_square_eq {V : ℕ} (hV : 0 < V) (X : ℕ) :
    let w (n d : ℕ) := if V < n / d then Real.log (((n / d : ℕ) : ℝ) / V) else 0
    (∑ n ∈ Finset.Icc 1 X,
        ((∑ d ∈ n.divisors, logMobiusWeight V d) -
            (ArithmeticFunction.vonMangoldt n + (if n = 1 then Real.log V else 0))) ^
          2) =
      ∑ d ∈ Finset.Icc 1 (X / V),
        ∑ e ∈ Finset.Icc 1 (X / V),
          let l := Nat.lcm d e
          ((ArithmeticFunction.moebius (l / d) : ℝ) * ArithmeticFunction.moebius (l / e)) *
            ∑ m ∈ (Finset.Icc 1 (X / l)).filter (fun m ↦ ((l / d) * (l / e)).Coprime m),
              (ArithmeticFunction.moebius m : ℝ) ^ 2 * (w (l * m) d * w (l * m) e) := by
  intro w
  rw [← complement_moebius_square_eq (X / V) X w]
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  rw [sum_logMobiusWeight_switch hV, add_sub_cancel_left]
  let S := (Finset.Icc 1 (X / V)).filter (fun d ↦ d ∣ n)
  have heq : n.divisors.filter (fun d ↦ V < n / d) = S.filter (fun d ↦ V < n / d) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hd, hv⟩ := Finset.mem_filter.mp hd
      have hb :=
        (Nat.mul_le_mul_right d hv.le).trans
          ((Nat.div_mul_le_self n d).trans (Finset.mem_Icc.mp hn).2)
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr
                  ⟨Nat.pos_of_mem_divisors hd,
                    (Nat.le_div_iff_mul_le hV).mpr ((Nat.mul_comm d V) ▸ hb)⟩,
                Nat.dvd_of_mem_divisors hd⟩,
            hv⟩
    · intro hd
      obtain ⟨hd, hv⟩ := Finset.mem_filter.mp hd
      exact
        Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, ne_of_gt (Finset.mem_Icc.mp hn).1⟩,
            hv⟩
  rw [heq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hv : V < n / d <;> simp only [w, hv, ite_true, ite_false, mul_zero]

/-- Inclusion-exclusion for positive integers avoiding a finite set of divisors.
For each subset the common multiples are counted by the floor at its lcm. -/
theorem count_avoiding_divisors (F : Finset ℕ) (X : ℕ) :
    (((Finset.Icc 1 X).filter (fun n ↦ ∀ q ∈ F, ¬q ∣ n)).card : ℝ) =
      ∑ T ∈ F.powerset, (-1 : ℝ) ^ T.card * ((X / T.lcm id : ℕ) : ℝ) := by
  have hp (n : ℕ) :
    (if ∀ q ∈ F, ¬q ∣ n then (1 : ℝ) else 0) =
      ∑ T ∈ F.powerset, if T.lcm id ∣ n then (-1 : ℝ) ^ T.card else 0 := by
    rw [← Finset.prod_boole]
    have hq (q : ℕ) : (if ¬q ∣ n then (1 : ℝ) else 0) = (if q ∣ n then -1 else 0) + 1 := by
      by_cases h : q ∣ n <;>
        simp only [h, not_true_eq_false, not_false_eq_true, ite_true, ite_false, neg_add_cancel,
          zero_add]
    simp only [hq, Finset.prod_add, Finset.prod_const_one, mul_one, Finset.prod_ite_zero,
      Finset.prod_const, Finset.lcm_dvd_iff, id_eq]
  have hc (a : ℕ) : ((Finset.Icc 1 X).filter (fun n ↦ a ∣ n)).card = X / a := by
    have he :
      (Finset.Icc 1 X).filter (fun n ↦ a ∣ n) =
        (Finset.range (X + 1)).filter (fun n ↦ n ≠ 0 ∧ a ∣ n) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff,
        ← Nat.pos_iff_ne_zero, and_assoc, and_left_comm]
      rfl
    rw [he, Nat.card_multiples']
  calc
    _ = ∑ n ∈ Finset.Icc 1 X, (if ∀ q ∈ F, ¬q ∣ n then (1 : ℝ) else 0) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      simp only [hp]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hc, mul_comm]

/-- The coprime squarefree mass in a prefix is an alternating floor sum.
Exclude the prime factors of the positive modulus and the prime squares whose
prime base is at most the prefix length, then apply finite inclusion-exclusion. -/
theorem coprime_moebius_square_count {k : ℕ} (hk : 0 < k) (X : ℕ) :
    let F := k.primeFactors ∪ ((Finset.Icc 1 X).filter Nat.Prime).image (fun p ↦ p * p)
    (∑ n ∈ (Finset.Icc 1 X).filter (fun n ↦ k.Coprime n), (ArithmeticFunction.moebius n : ℝ) ^ 2) =
      ∑ T ∈ F.powerset, (-1 : ℝ) ^ T.card * ((X / T.lcm id : ℕ) : ℝ) := by
  intro F
  rw [← count_avoiding_divisors]
  have ha (n : ℕ) (hn : n ∈ Finset.Icc 1 X) : (∀ q ∈ F, ¬q ∣ n) ↔ k.Coprime n ∧ Squarefree n := by
    constructor
    · intro h
      refine
        ⟨Nat.coprime_of_dvd (fun p hp hpk hpn ↦ ?_),
          Nat.squarefree_iff_prime_squarefree.mpr (fun p hp hs ↦ ?_)⟩
      · exact h p (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp, hpk, hk.ne'⟩)) hpn
      · have hpX :=
          (Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 ((dvd_mul_right p p).trans hs)).trans
            (Finset.mem_Icc.mp hn).2
        exact
          h _
            (Finset.mem_union_right _
              (Finset.mem_image.mpr
                ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hpX⟩, hp⟩, rfl⟩))
            hs
    · rintro ⟨hc, hs⟩ q hq
      rcases Finset.mem_union.mp hq with hq | hq
      · obtain ⟨hp, hpk, _⟩ := Nat.mem_primeFactors.mp hq
        exact fun hqn ↦ (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hp, hpk, hqn⟩) hc
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact Nat.squarefree_iff_prime_squarefree.mp hs p (Finset.mem_filter.mp hp).2
  have hc1 (S : Finset ℕ) : (S.card : ℝ) = ∑ _ ∈ S, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hc1]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
  by_cases hc : k.Coprime n <;> by_cases hs : Squarefree n <;>
    simp only [ha n hn, hc, hs, and_true, ite_self, and_self, and_false, ite_true, ite_false,
      Int.cast_one, Int.cast_zero]

/-- For a positive index at most `X`, expand its squarefree indicator over
square divisors. The ordinary integer square root of `X` bounds every index
of this sum, while the divisibility root identifies its exact support. -/
theorem moebius_square_eq_square_divisors {n X : ℕ} (hn : 0 < n) (hnX : n ≤ X) :
    (ArithmeticFunction.moebius n : ℝ) ^ 2 =
      ∑ d ∈ (Finset.Icc 1 X.sqrt).filter (fun d ↦ d ^ 2 ∣ n),
        (ArithmeticFunction.moebius d : ℝ) := by
  have hr := Nat.floorRoot_ne_zero.mpr (show (2 : ℕ) ≠ 0 ∧ n ≠ 0 from ⟨by decide, hn.ne'⟩)
  have he : (Finset.Icc 1 X.sqrt).filter (fun d ↦ d ^ 2 ∣ n) = (Nat.floorRoot 2 n).divisors := by
    ext d
    constructor
    · intro hd
      exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_iff_dvd_floorRoot.mp (Finset.mem_filter.mp hd).2, hr⟩
    · intro hd
      have hs := Nat.pow_dvd_iff_dvd_floorRoot.mpr (Nat.dvd_of_mem_divisors hd)
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr
              ⟨Nat.pos_of_mem_divisors hd, Nat.le_sqrt'.mpr ((Nat.le_of_dvd hn hs).trans hnX)⟩,
            hs⟩
  have hf : Squarefree n ↔ Nat.floorRoot 2 n = 1 := by
    constructor
    · intro hs
      exact
        Nat.isUnit_iff.mp
          (hs _ (by simpa only [pow_two] using (Nat.floorRoot_pow_dvd (n := 2) (a := n))))
    · intro h d hd
      apply Nat.isUnit_iff.mpr
      apply Nat.dvd_one.mp
      rw [← h, ← Nat.pow_dvd_iff_dvd_floorRoot, pow_two]
      exact hd
  rw [he, sum_moebius_divisor_real, ArithmeticFunction.one_apply, ← Int.cast_pow,
    ArithmeticFunction.moebius_sq]
  by_cases h : Squarefree n
  · rw [ite_eq_left h, ite_eq_left (hf.mp h), Int.cast_one]
  · rw [ite_eq_right h, ite_eq_right (fun he ↦ h (hf.mpr he)), Int.cast_zero]

/-- Count squarefree integers coprime to `k` by sieving square divisors only
up to the integer square root. A surviving square divisor leaves a coprime
prefix of length `X / d²`. -/
theorem coprime_square_count_sqrt (k X : ℕ) :
    (∑ n ∈ (Finset.Icc 1 X).filter (fun n ↦ k.Coprime n), (ArithmeticFunction.moebius n : ℝ) ^ 2) =
      ∑ d ∈ (Finset.Icc 1 X.sqrt).filter (fun d ↦ k.Coprime d),
        (ArithmeticFunction.moebius d : ℝ) *
          (((Finset.Icc 1 (X / d ^ 2)).filter (fun m ↦ k.Coprime m)).card : ℝ) := by
  let f (n d : ℕ) : ℝ :=
    if d ^ 2 ∣ n then (if k.Coprime n then (ArithmeticFunction.moebius d : ℝ) else 0) else 0
  have hn (n : ℕ) (h : n ∈ Finset.Icc 1 X) :
    (if k.Coprime n then (ArithmeticFunction.moebius n : ℝ) ^ 2 else 0) =
      ∑ d ∈ Finset.Icc 1 X.sqrt, f n d := by
    rw [moebius_square_eq_square_divisors (Finset.mem_Icc.mp h).1 (Finset.mem_Icc.mp h).2,
      Finset.sum_filter]
    by_cases hc : k.Coprime n
    · simp only [f, ite_eq_left hc]
    · simp only [f, ite_eq_right hc, ite_self, Finset.sum_const_zero]
  rw [Finset.sum_filter, Finset.sum_congr rfl hn, Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  have hp : 0 < d ^ 2 := pow_pos (Finset.mem_Icc.mp hd).1 2
  change (∑ n ∈ Finset.Icc 1 X, if d ^ 2 ∣ n then _ else 0) = _
  rw [← Finset.sum_filter, sum_multiples_eq_quotient hp]
  by_cases hc : k.Coprime d
  · simp only [Nat.coprime_mul_iff_right, pow_two, and_self, and_iff_right hc, ite_eq_left hc]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  · simp only [Nat.coprime_mul_iff_right, pow_two, hc, false_and, ite_false, Finset.sum_const_zero]

/-- For a positive modulus, its prime divisors are precisely the divisibility
conditions to exclude from a coprime prefix. -/
private theorem coprime_prefix_filter {k : ℕ} (hk : 0 < k) (Y : ℕ) :
    (Finset.Icc 1 Y).filter (fun m ↦ k.Coprime m) =
      (Finset.Icc 1 Y).filter (fun m ↦ ∀ p ∈ k.primeFactors, ¬p ∣ m) := by
  apply Finset.filter_congr
  intro m _
  constructor
  · intro hc p hp hpm
    obtain ⟨hpp, hpk, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hpp, hpk, hpm⟩ hc
  · intro h
    exact Nat.coprime_of_dvd fun p hp hpk ↦ h p (Nat.mem_primeFactors.mpr ⟨hp, hpk, hk.ne'⟩)

/-- Summing the inclusion-exclusion density over one complete period gives
the totient divided by the positive modulus, since each subset lcm divides it. -/
theorem prime_subset_density_eq_totient {k : ℕ} (hk : 0 < k) :
    (∑ T ∈ k.primeFactors.powerset, (-1 : ℝ) ^ T.card / ((T.lcm id : ℕ) : ℝ)) =
      (k.totient : ℝ) / k := by
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hk.ne')).mpr
  have hc := Nat.filter_coprime_Ico_eq_totient k 1
  rw [Nat.add_comm 1 k, Finset.Ico_add_one_right_eq_Icc] at hc
  rw [← hc, coprime_prefix_filter hk, count_avoiding_divisors, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro T hT
  have hd : T.lcm id ∣ k :=
    Finset.lcm_dvd_iff.mpr (fun p hp ↦ Nat.dvd_of_mem_primeFactors (Finset.mem_powerset.mp hT hp))
  rw [Nat.cast_div hd (Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hd hk).ne')]
  ring

/-- For a positive modulus, count coprime indices up to the integer quotient
`X / b` by inclusion-exclusion and remove the floors. Each subset of the
prime divisors contributes at most one unit of rounding error. -/
theorem coprime_prefix_rounding {k : ℕ} (hk : 0 < k) (X b : ℕ) :
    let P := k.primeFactors.powerset
    |(((Finset.Icc 1 (X / b)).filter (fun m ↦ k.Coprime m)).card : ℝ) -
          ∑ T ∈ P, (-1 : ℝ) ^ T.card * ((X : ℝ) / (b * T.lcm id : ℕ))| ≤
      (2 : ℝ) ^ k.primeFactors.card := by
  intro P
  rw [coprime_prefix_filter hk, count_avoiding_divisors]
  change |(∑ T ∈ P, _) - ∑ T ∈ P, _| ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _T ∈ P, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro T _
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.div_div_eq_div_mul]
      exact multiple_count_error_le X _
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powerset, Nat.cast_pow,
        Nat.cast_ofNat]

/-- Approximate the squarefree coprime prefix by the truncated reciprocal
square sum times the totient density of the modulus. The error is at most the integer
square root times the number of subsets of prime divisors of the modulus. -/
theorem coprime_square_count_rounding {k : ℕ} (hk : 0 < k) (X : ℕ) :
    let D := (Finset.Icc 1 X.sqrt).filter (fun d ↦ k.Coprime d)
    |(∑ n ∈ (Finset.Icc 1 X).filter (fun n ↦ k.Coprime n), (ArithmeticFunction.moebius n : ℝ) ^ 2) -
          (∑ d ∈ D, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) *
            ((X : ℝ) * ((k.totient : ℝ) / k))| ≤
      (X.sqrt : ℝ) * 2 ^ k.primeFactors.card := by
  intro D
  rw [← prime_subset_density_eq_totient hk]
  let A := ∑ T ∈ k.primeFactors.powerset, (-1 : ℝ) ^ T.card / ((T.lcm id : ℕ) : ℝ)
  rw [coprime_square_count_sqrt, Finset.sum_mul]
  change |(∑ d ∈ D, _) - ∑ d ∈ D, _| ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ D, (2 : ℝ) ^ k.primeFactors.card := by
      apply Finset.sum_le_sum
      intro d _
      have h := coprime_prefix_rounding hk X (d ^ 2)
      have he :
        (∑ T ∈ k.primeFactors.powerset, (-1 : ℝ) ^ T.card * ((X : ℝ) / (d ^ 2 * T.lcm id : ℕ))) =
          ((X : ℝ) * A) / (d : ℝ) ^ 2 := by
        dsimp only [A]
        rw [Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro T _
        simp only [Nat.cast_mul, Nat.cast_pow, div_eq_mul_inv, mul_inv_rev]
        ring
      dsimp only at h
      rw [he] at h
      rw [div_mul_eq_mul_div, mul_div_assoc, ← mul_sub, abs_mul]
      have hm : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans h
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by norm_num only : (0 : ℝ) ≤ 2) _)
      exact
        Nat.cast_le.mpr
          ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]))

/-- For two positive nested cutoffs, the change in the coprime Möbius sum
with reciprocal-square weights is bounded by the reciprocal of the lower cutoff. -/
private theorem coprime_square_tail_le (k : ℕ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    let S (t : ℕ) := (Finset.Icc 1 t).filter (fun d ↦ k.Coprime d)
    let f (d : ℕ) := (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
    |(∑ d ∈ S b, f d) - ∑ d ∈ S a, f d| ≤ (a : ℝ)⁻¹ := by
  intro S f
  have hs : S a ⊆ S b := Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hab)
  rw [← Finset.sum_sdiff_eq_sub hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ S b \ S a, ((d : ℝ) ^ 2)⁻¹ := by
      apply Finset.sum_le_sum
      intro d _
      dsimp only [f]
      rw [abs_div, abs_of_nonneg (sq_nonneg (d : ℝ)), ← one_div]
      have hm : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      exact div_le_div_of_nonneg_right hm (sq_nonneg _)
    _ ≤ ∑ d ∈ Finset.Ioc a b, ((d : ℝ) ^ 2)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun d _ _ ↦ inv_nonneg.mpr (sq_nonneg _))
      intro d hd
      obtain ⟨hdb, hda⟩ := Finset.mem_sdiff.mp hd
      obtain ⟨hdb, hc⟩ := Finset.mem_filter.mp hdb
      obtain ⟨hd₀, hdb⟩ := Finset.mem_Icc.mp hdb
      exact
        Finset.mem_Ioc.mpr
          ⟨lt_of_not_ge (fun h ↦ hda (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd₀, h⟩, hc⟩)),
            hdb⟩
    _ ≤ _ :=
      (sum_Ioc_inv_sq_le_sub (α := ℝ) ha.ne' hab).trans
        (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg b)))

/-- With a common reciprocal-square cutoff at least the integer square root,
the coprime squarefree mass has a linear main term. Extending the coefficient
costs at most the length divided by its integer square root. -/
theorem coprime_square_count_fixed {k X Y : ℕ} (hk : 0 < k) (hX : 0 < X) (hY : X.sqrt ≤ Y) :
    let B (t : ℕ) :=
      ∑ d ∈ (Finset.Icc 1 t).filter (fun d ↦ k.Coprime d),
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
    |(∑ n ∈ (Finset.Icc 1 X).filter (fun n ↦ k.Coprime n), (ArithmeticFunction.moebius n : ℝ) ^ 2) -
          B Y * ((X : ℝ) * ((k.totient : ℝ) / k))| ≤
      (X.sqrt : ℝ) * 2 ^ k.primeFactors.card + (X : ℝ) / X.sqrt := by
  intro B
  let A := (X : ℝ) * ((k.totient : ℝ) / k)
  let Q :=
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n ↦ k.Coprime n), (ArithmeticFunction.moebius n : ℝ) ^ 2
  change |Q - B Y * A| ≤ _
  have hr : |Q - B X.sqrt * A| ≤ _ := coprime_square_count_rounding hk X
  have ht : |B Y - B X.sqrt| ≤ _ := coprime_square_tail_le k (Nat.sqrt_pos.mpr hX) hY
  have hA : 0 ≤ A :=
    mul_nonneg (Nat.cast_nonneg X) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hax : A ≤ X :=
    mul_le_of_le_one_right (Nat.cast_nonneg X)
      ((div_le_one (Nat.cast_pos.mpr hk)).mpr (Nat.cast_le.mpr (Nat.totient_le k)))
  refine (abs_sub_le (Q) (B X.sqrt * A) (B Y * A)).trans (add_le_add hr ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg hA, abs_sub_comm, div_eq_mul_inv, mul_comm (X : ℝ)]
  exact mul_le_mul ht hax hA (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- For a nonnegative increasing weight, uniform control of all positive
prefix sums gives a weighted sum bounded by twice the last weight times
the prefix error. The proof telescopes the successive weight increments. -/
theorem abs_weighted_prefix_le (g w : ℕ → ℝ) (N : ℕ) {E : ℝ} (hE : 0 ≤ E) (hw : Monotone w)
    (hw₀ : 0 ≤ w 0) (hg : ∀ t ≤ N, |∑ i ∈ Finset.Ioc 0 t, g i| ≤ E) :
    |∑ i ∈ Finset.Ioc 0 N, w i * g i| ≤ 2 * w N * E := by
  let S (t : ℕ) := ∑ i ∈ Finset.Ioc 0 t, g i
  let A (t : ℕ) := ∑ i ∈ Finset.Ioc 0 t, w i * g i
  have h (t : ℕ) (ht : t ≤ N) : |A t - w t * S t| ≤ (w t - w 0) * E := by
    induction t with
    | zero =>
      simp only [A, S, Finset.Ioc_self, Finset.sum_empty, mul_zero, sub_self, abs_zero, zero_mul,
        le_refl]
    | succ t ih =>
      have htN := (Nat.le_succ t).trans ht
      have hh :
        A (t + 1) - w (t + 1) * S (t + 1) = (A t - w t * S t) - (w (t + 1) - w t) * S t := by
        simp only [A, S, Finset.sum_Ioc_succ_top (Nat.zero_le t)]
        ring
      rw [hh]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hw (Nat.le_succ t)))]
      have hb := mul_le_mul_of_nonneg_left (hg t htN) (sub_nonneg.mpr (hw (Nat.le_succ t)))
      change (w (t + 1) - w t) * |S t| ≤ _ at hb
      linarith only [ih htN, hb]
  have hn := hw₀.trans (hw (Nat.zero_le N))
  have hs := mul_le_mul_of_nonneg_left (hg N le_rfl) hn
  change w N * |S N| ≤ _ at hs
  have ha := abs_add_le (A N - w N * S N) (w N * S N)
  rw [sub_add_cancel, abs_mul, abs_of_nonneg hn] at ha
  change |A N| ≤ _
  linarith only [ha, hs, h N le_rfl, mul_nonneg hw₀ hE]

/-- The error coefficient for counting coprime squares is nonnegative for
every modulus, since its variable part is a power of two. This sign is also
needed when the switched pair error is squared. -/
private theorem coprimeErrorScale_nonneg (k : ℕ) : 0 ≤ (2 : ℝ) ^ k.primeFactors.card + 4 := by
  exact add_nonneg (pow_nonneg zero_le_two _) (by norm_num only)

/-- A nonnegative increasing weight on a coprime squarefree prefix has a
linear-density approximation with error controlled by its terminal value.
A single reciprocal-square cutoff works for all prefixes up to the length. -/
theorem coprime_square_weighted_error {k N Y : ℕ} (hk : 0 < k) (hY : N.sqrt ≤ Y) (w : ℕ → ℝ)
    (hw : Monotone w) (hw₀ : 0 ≤ w 0) :
    let C :=
      (∑ d ∈ (Finset.Icc 1 Y).filter (fun d ↦ k.Coprime d),
          (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) *
        ((k.totient : ℝ) / k)
    |∑ i ∈ Finset.Ioc 0 N,
          w i * ((if k.Coprime i then (ArithmeticFunction.moebius i : ℝ) ^ 2 else 0) - C)| ≤
      2 * w N * ((N.sqrt : ℝ) * (2 ^ k.primeFactors.card + 4)) := by
  intro C
  have hscale := coprimeErrorScale_nonneg k
  apply abs_weighted_prefix_le _ _ _ (mul_nonneg (Nat.cast_nonneg _) hscale) hw hw₀
  intro t ht
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero,
    nsmul_eq_mul]
  by_cases hz : t = 0
  · subst t
    simp only [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, Nat.cast_zero, zero_mul,
      sub_self, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hscale
  have hp := Nat.pos_of_ne_zero hz
  have hs := Nat.sqrt_pos.mpr hp
  have hst := Nat.sqrt_le_sqrt ht
  have h := coprime_square_count_fixed hk hp (hst.trans hY)
  dsimp only at h
  rw [← Finset.Icc_succ_left_eq_Ioc 0 t]
  have he : (t : ℝ) / t.sqrt ≤ 4 * t.sqrt := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hs)).mpr
    have ha : (t : ℝ) ≤ ((t.sqrt : ℝ) + 1) ^ 2 := by exact_mod_cast (Nat.lt_succ_sqrt' t).le
    have hb : (1 : ℝ) ≤ t.sqrt := by exact_mod_cast hs
    have ht₀ : 0 ≤ 3 * (t.sqrt : ℝ) + 1 :=
      add_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _)) zero_le_one
    nlinarith only [ha, mul_nonneg (sub_nonneg.mpr hb) ht₀]
  have hc :
    (t : ℝ) * C =
      (∑ d ∈ (Finset.Icc 1 Y).filter (fun d ↦ k.Coprime d),
          (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) *
        ((t : ℝ) * ((k.totient : ℝ) / k)) := by
    dsimp only [C]
    ring
  rw [hc]
  refine h.trans ((add_le_add le_rfl he).trans ?_)
  rw [show
      (t.sqrt : ℝ) * 2 ^ k.primeFactors.card + 4 * t.sqrt =
        (t.sqrt : ℝ) * (2 ^ k.primeFactors.card + 4)
      by ring]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hst) hscale

/-- The complementary logarithmic weight at quotient `q` is zero up to
the cutoff `V` and equals the logarithm of the quotient ratio above it. -/
noncomputable def complementLog (V q : ℕ) : ℝ :=
  if V < q then Real.log ((q : ℝ) / V) else 0

/-- For a positive cutoff, the complementary logarithm is nonnegative. -/
private theorem complementLog_nonneg {V : ℕ} (hV : 0 < V) (q : ℕ) : 0 ≤ complementLog V q := by
  unfold complementLog
  split
  · rename_i h
    exact Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hV)).mpr (Nat.cast_le.mpr h.le))
  · exact le_rfl

/-- Increasing the quotient preserves the order across the cutoff and
within the positive logarithmic branch. -/
private theorem complementLog_mono {V : ℕ} (hV : 0 < V) : Monotone (complementLog V) := by
  intro a b hab
  by_cases ha : V < a
  · rw [complementLog, ite_eq_left ha, complementLog, ite_eq_left (ha.trans_le hab)]
    exact
      Real.log_le_log (div_pos (Nat.cast_pos.mpr (hV.trans ha)) (Nat.cast_pos.mpr hV))
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (Nat.cast_nonneg V))
  · rw [complementLog, ite_eq_right ha]
    exact complementLog_nonneg hV b

/-- For a pair of positive divisors, approximate the inner logarithmic sum
in the switched second moment by the coprime squarefree density times its
unrestricted weighted sum. The terminal weight bounds the partial summation error. -/
theorem complement_pair_log_error {V d e : ℕ} (hV : 0 < V) (hd : 0 < d) (he : 0 < e) (X Y : ℕ)
    (hY : (X / Nat.lcm d e).sqrt ≤ Y) :
    let l := Nat.lcm d e
    let k := (l / d) * (l / e)
    let N := X / l
    let w (m : ℕ) := complementLog V (l * m / d) * complementLog V (l * m / e)
    let C :=
      (∑ j ∈ (Finset.Icc 1 Y).filter (fun j ↦ k.Coprime j),
          (ArithmeticFunction.moebius j : ℝ) / (j : ℝ) ^ 2) *
        ((k.totient : ℝ) / k)
    |(∑ m ∈ (Finset.Icc 1 N).filter (fun m ↦ k.Coprime m),
            (ArithmeticFunction.moebius m : ℝ) ^ 2 * w m) -
          C * ∑ m ∈ Finset.Icc 1 N, w m| ≤
      2 * w N * ((N.sqrt : ℝ) * (2 ^ k.primeFactors.card + 4)) := by
  intro l k N w C
  have hl := Nat.lcm_pos hd he
  have hk : 0 < k :=
    Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hl (Nat.dvd_lcm_left d e)) hd)
      (Nat.div_pos (Nat.le_of_dvd hl (Nat.dvd_lcm_right d e)) he)
  have hm (a : ℕ) : Monotone (fun m ↦ complementLog V (l * m / a)) := fun _ _ h ↦
    complementLog_mono hV (Nat.div_le_div_right (Nat.mul_le_mul_left l h))
  have hw : Monotone w := fun _ _ h ↦
    mul_le_mul (hm d h) (hm e h) (complementLog_nonneg hV _) (complementLog_nonneg hV _)
  have hb :=
    coprime_square_weighted_error hk hY w hw
      (mul_nonneg (complementLog_nonneg hV _) (complementLog_nonneg hV _))
  change
    |∑ m ∈ Finset.Ioc 0 N,
          w m * ((if k.Coprime m then (ArithmeticFunction.moebius m : ℝ) ^ 2 else 0) - C)| ≤
      _ at hb
  rw [← Finset.Icc_succ_left_eq_Ioc 0 N] at hb
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_ite, mul_zero] at hb
  rw [← Finset.sum_filter, mul_comm _ C] at hb
  have hh (m : ℕ) :
    w m * (ArithmeticFunction.moebius m : ℝ) ^ 2 = (ArithmeticFunction.moebius m : ℝ) ^ 2 * w m :=
    mul_comm _ _
  simp only [hh] at hb
  exact hb

/-- Replace every inner sum of the switched remainder moment by its common-cutoff
density approximation. The main term retains the signed Möbius pair coefficients;
the error sums the terminal-weight bounds over the complementary divisor pairs. -/
theorem cutoff_square_density_error {V : ℕ} (hV : 0 < V) (X Y : ℕ) (hY : X.sqrt ≤ Y) :
    let D := Finset.Icc 1 (X / V)
    let l (d e : ℕ) := Nat.lcm d e
    let k (d e : ℕ) := (l d e / d) * (l d e / e)
    let N (d e : ℕ) := X / l d e
    let w (d e m : ℕ) := complementLog V (l d e * m / d) * complementLog V (l d e * m / e)
    let c (d e : ℕ) :=
      (ArithmeticFunction.moebius (l d e / d) : ℝ) * ArithmeticFunction.moebius (l d e / e)
    let C (q : ℕ) :=
      (∑ j ∈ (Finset.Icc 1 Y).filter (fun j ↦ q.Coprime j),
          (ArithmeticFunction.moebius j : ℝ) / (j : ℝ) ^ 2) *
        ((q.totient : ℝ) / q)
    |(∑ n ∈ Finset.Icc 1 X,
            ((∑ d ∈ n.divisors, logMobiusWeight V d) -
                (ArithmeticFunction.vonMangoldt n + (if n = 1 then Real.log V else 0))) ^
              2) -
          ∑ d ∈ D, ∑ e ∈ D, c d e * (C (k d e) * ∑ m ∈ Finset.Icc 1 (N d e), w d e m)| ≤
      ∑ d ∈ D,
        ∑ e ∈ D,
          |c d e| *
            (2 * w d e (N d e) * (((N d e).sqrt : ℝ) * (2 ^ (k d e).primeFactors.card + 4))) := by
  intro D l k N w c C
  let S (d e : ℕ) :=
    ∑ m ∈ (Finset.Icc 1 (N d e)).filter (fun m ↦ (k d e).Coprime m),
      (ArithmeticFunction.moebius m : ℝ) ^ 2 * w d e m
  let M (d e : ℕ) := C (k d e) * ∑ m ∈ Finset.Icc 1 (N d e), w d e m
  rw [cutoff_remainder_square_eq hV]
  change |(∑ d ∈ D, ∑ e ∈ D, c d e * S d e) - ∑ d ∈ D, ∑ e ∈ D, c d e * M d e| ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he ↦ ?_)
  rw [← mul_sub, abs_mul]
  exact
    mul_le_mul_of_nonneg_left
      (complement_pair_log_error hV (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he).1 X Y
        ((Nat.sqrt_le_sqrt (Nat.div_le_self X _)).trans hY))
      (abs_nonneg _)

/-- Cauchy-Schwarz absorbs the square root of each lcm quotient in a
weighted pair error. The remaining factor is the second moment of the weights,
and the reciprocal lcm sum costs at most a harmonic cube. -/
theorem weighted_lcm_sqrt_sum_le (D X : ℕ) (w : ℕ → ℕ → ℝ) :
    (∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, w d e * ((X / Nat.lcm d e).sqrt : ℝ)) ^ 2 ≤
      (∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, w d e ^ 2) *
        ((X : ℝ) * (∑ j ∈ Finset.Icc 1 D, 1 / (j : ℝ)) ^ 3) := by
  let S := Finset.Icc 1 D
  have h :=
    Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ S) (fun p ↦ w p.1 p.2)
      (fun p ↦ ((X / Nat.lcm p.1 p.2).sqrt : ℝ))
  simp only [Finset.sum_product] at h
  refine
    h.trans
      (mul_le_mul_of_nonneg_left ?_
        (Finset.sum_nonneg (fun d _ ↦ Finset.sum_nonneg (fun e _ ↦ sq_nonneg (w d e)))))
  calc
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, (X : ℝ) * (1 / (Nat.lcm d e : ℝ)) := by
      apply Finset.sum_le_sum
      intro d _
      apply Finset.sum_le_sum
      intro e _
      rw [mul_one_div]
      have hsq : (((X / Nat.lcm d e).sqrt : ℝ)) ^ 2 ≤ ((X / Nat.lcm d e : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_sqrt'.mp (le_refl (X / Nat.lcm d e).sqrt)
      exact hsq.trans Nat.cast_div_le
    _ = (X : ℝ) * (∑ d ∈ S, ∑ e ∈ S, 1 / (Nat.lcm d e : ℝ)) := by simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_lcm_mass_le D) (Nat.cast_nonneg X)

/-- For positive divisors, the local prime-subset factor of their two
complements is at most the product of the factors at the original divisors. -/
theorem complement_prime_factor_le {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    let l := Nat.lcm d e
    (2 : ℝ) ^ ((l / d) * (l / e)).primeFactors.card ≤
      (2 : ℝ) ^ d.primeFactors.card * 2 ^ e.primeFactors.card := by
  intro l
  have hp : l / d ∣ e :=
    (Nat.div_dvd_iff_dvd_mul (Nat.dvd_lcm_left d e) hd).mpr (Nat.lcm_dvd_mul d e)
  have hq : l / e ∣ d :=
    (Nat.div_dvd_iff_dvd_mul (Nat.dvd_lcm_right d e) he).mpr
      ((Nat.mul_comm d e) ▸ Nat.lcm_dvd_mul d e)
  have hsub := Nat.primeFactors_mono (Nat.mul_dvd_mul hq hp) (Nat.mul_pos hd he).ne'
  rw [Nat.mul_comm (l / e), Nat.primeFactors_mul hd.ne' he.ne'] at hsub
  rw [← pow_add]
  exact
    pow_le_pow_right₀ (by norm_num only : (1 : ℝ) ≤ 2)
      ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))

/-- At any natural cutoff, the finite harmonic sum is nonnegative by the
sign of each reciprocal. This allows powers of the sum in the pair estimates. -/
private theorem harmonicPrefix_nonneg (D : ℕ) : 0 ≤ ∑ j ∈ Finset.Icc 1 D, 1 / (j : ℝ) := by
  exact Finset.sum_nonneg fun j _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg j)

/-- Summing the squarefree-count error factors over all complementary pairs
costs a single fourth-power prime-factor moment and a harmonic cube after
squaring. This bound is independent of the individual lcm quotients. -/
theorem complement_error_mass_sq_le (D X : ℕ) :
    let S := Finset.Icc 1 D
    let k (d e : ℕ) := (Nat.lcm d e / d) * (Nat.lcm d e / e)
    (∑ d ∈ S, ∑ e ∈ S, (2 ^ (k d e).primeFactors.card + 4 : ℝ) * ((X / Nat.lcm d e).sqrt : ℝ)) ^ 2 ≤
      (25 * (∑ d ∈ S, (4 : ℝ) ^ d.primeFactors.card) ^ 2) *
        ((X : ℝ) * (∑ j ∈ S, 1 / (j : ℝ)) ^ 3) := by
  intro S k
  let f (d : ℕ) := (2 : ℝ) ^ d.primeFactors.card
  have h (d e : ℕ) (hd : d ∈ S) (he : e ∈ S) :
    (2 ^ (k d e).primeFactors.card + 4 : ℝ) ^ 2 ≤
      25 * ((4 : ℝ) ^ d.primeFactors.card * 4 ^ e.primeFactors.card) := by
    have hp := complement_prime_factor_le (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he).1
    change (2 : ℝ) ^ (k d e).primeFactors.card ≤ f d * f e at hp
    have hf (i : ℕ) : 1 ≤ f i := one_le_pow₀ (by norm_num only : (1 : ℝ) ≤ 2)
    have hone := one_le_mul_of_one_le_of_one_le (hf d) (hf e)
    have hb : (2 : ℝ) ^ (k d e).primeFactors.card + 4 ≤ 5 * (f d * f e) := by
      linarith only [hp, hone]
    have hs := pow_le_pow_left₀ (coprimeErrorScale_nonneg _) hb 2
    have heq (i : ℕ) : f i ^ 2 = 4 ^ i.primeFactors.card := by
      dsimp only [f]
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num only
    simpa only [mul_pow, heq, show (5 : ℝ) ^ 2 = 25 by norm_num only] using hs
  refine
    (weighted_lcm_sqrt_sum_le D X (fun d e ↦ (2 : ℝ) ^ (k d e).primeFactors.card + 4)).trans
      (mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (Nat.cast_nonneg X) (pow_nonneg (harmonicPrefix_nonneg D) 3)))
  calc
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, 25 * ((4 : ℝ) ^ d.primeFactors.card * 4 ^ e.primeFactors.card) :=
      Finset.sum_le_sum fun d hd ↦ Finset.sum_le_sum fun e he ↦ h d e hd he
    _ = _ := by
      simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm

/-- The sum of four to the number of distinct prime factors is at most the
second moment of the divisor count, hence at most the length times a harmonic cube. -/
theorem sum_four_pow_prime_card_le (D : ℕ) :
    (∑ n ∈ Finset.Icc 1 D, (4 : ℝ) ^ n.primeFactors.card) ≤
      (D : ℝ) * (∑ j ∈ Finset.Icc 1 D, 1 / (j : ℝ)) ^ 3 := by
  have h := short_divisor_count_square_le D D
  rw [← Finset.Icc_succ_left_eq_Ioc 0 D] at h
  refine (Finset.sum_le_sum fun n hn ↦ ?_).trans h
  obtain ⟨hn₀, hnD⟩ := Finset.mem_Icc.mp hn
  have he : (Finset.Icc 1 D).filter (fun d ↦ d ∣ n) = n.divisors := by
    ext d
    constructor
    · intro hd
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, ne_of_gt hn₀⟩
    · intro hd
      have hdv := Nat.dvd_of_mem_divisors hd
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd hn₀ hdv).trans hnD⟩, hdv⟩
  have hb : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    rw [Nat.card_divisors (ne_of_gt hn₀), ← Finset.prod_const]
    apply Finset.prod_le_prod
    intro p hp
    obtain ⟨hpp, hpn, hnn⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.succ_le_succ ((hpp.dvd_iff_one_le_factorization hnn).mp hpn)
  rw [he,
    show (4 : ℝ) ^ n.primeFactors.card = ((2 : ℝ) ^ n.primeFactors.card) ^ 2 by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num only]
  exact pow_le_pow_left₀ (pow_nonneg zero_le_two _) (by exact_mod_cast hb) 2

/-- The total arithmetic factor in the switched pair error has a bound
depending only on the length, the divisor cutoff and its harmonic sum. -/
theorem complement_error_mass_le (D X : ℕ) :
    let S := Finset.Icc 1 D
    let k (d e : ℕ) := (Nat.lcm d e / d) * (Nat.lcm d e / e)
    (∑ d ∈ S, ∑ e ∈ S, (2 ^ (k d e).primeFactors.card + 4 : ℝ) * ((X / Nat.lcm d e).sqrt : ℝ)) ^ 2 ≤
      25 * (D : ℝ) ^ 2 * X * (∑ j ∈ S, 1 / (j : ℝ)) ^ 9 := by
  intro S k
  let H := ∑ j ∈ S, 1 / (j : ℝ)
  have hH : 0 ≤ H := Finset.sum_nonneg fun j _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg j)
  have hs :=
    pow_le_pow_left₀
      (Finset.sum_nonneg fun j (_ : j ∈ S) ↦
        pow_nonneg (by norm_num only : (0 : ℝ) ≤ 4) j.primeFactors.card)
      (sum_four_pow_prime_card_le D) 2
  refine (complement_error_mass_sq_le D X).trans ?_
  change 25 * _ * ((X : ℝ) * H ^ 3) ≤ 25 * (D : ℝ) ^ 2 * X * H ^ 9
  calc
    _ ≤ 25 * ((D : ℝ) * H ^ 3) ^ 2 * ((X : ℝ) * H ^ 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num only))
        (mul_nonneg (Nat.cast_nonneg X) (pow_nonneg hH _))
    _ = _ := by ring

/-- Bound the complete sum of terminal-weight errors for complementary
pairs by a harmonic ninth power, using the largest logarithm at length `X`.
The square removes the square root from the lcm moment estimate. -/
theorem terminal_pair_errors_sq_le {V X : ℕ} (hV : 0 < V) (hVX : V ≤ X) :
    let D := X / V
    let S := Finset.Icc 1 D
    let l (d e : ℕ) := Nat.lcm d e
    let k (d e : ℕ) := (l d e / d) * (l d e / e)
    let N (d e : ℕ) := X / l d e
    let w (d e : ℕ) := complementLog V (l d e * N d e / d) * complementLog V (l d e * N d e / e)
    let c (d e : ℕ) :=
      (ArithmeticFunction.moebius (l d e / d) : ℝ) * ArithmeticFunction.moebius (l d e / e)
    (∑ d ∈ S,
          ∑ e ∈ S,
            |c d e| * (2 * w d e * (((N d e).sqrt : ℝ) * (2 ^ (k d e).primeFactors.card + 4)))) ^
        2 ≤
      100 * Real.log ((X : ℝ) / V) ^ 4 * (D : ℝ) ^ 2 * X * (∑ j ∈ S, 1 / (j : ℝ)) ^ 9 := by
  intro D S l k N w c
  let L := Real.log ((X : ℝ) / V)
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hV)).mpr (Nat.cast_le.mpr hVX))
  have hu {q : ℕ} (hq : q ≤ X) : complementLog V q ≤ L := by
    unfold complementLog
    split
    · rename_i h
      exact
        Real.log_le_log (div_pos (Nat.cast_pos.mpr (hV.trans h)) (Nat.cast_pos.mpr hV))
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hq) (Nat.cast_nonneg V))
    · exact hL
  let a (d e : ℕ) := (2 ^ (k d e).primeFactors.card + 4 : ℝ) * ((N d e).sqrt : ℝ)
  have ha (d e : ℕ) : 0 ≤ a d e := by
    exact mul_nonneg (coprimeErrorScale_nonneg _) (Nat.cast_nonneg _)
  have hw (d e : ℕ) : w d e ≤ L ^ 2 := by
    have hb : l d e * N d e ≤ X := (Nat.mul_comm _ _) ▸ Nat.div_mul_le_self X (l d e)
    rw [pow_two]
    exact
      mul_le_mul (hu ((Nat.div_le_self _ d).trans hb)) (hu ((Nat.div_le_self _ e).trans hb))
        (complementLog_nonneg hV _) hL
  have hc (d e : ℕ) : |c d e| ≤ 1 := by
    have hm (q : ℕ) : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
    dsimp only [c]
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hm _)).trans (hm _)
  let t (d e : ℕ) := |c d e| * (2 * w d e * a d e)
  have ht (d e : ℕ) : 0 ≤ t d e := by
    have hw₀ : 0 ≤ w d e := mul_nonneg (complementLog_nonneg hV _) (complementLog_nonneg hV _)
    exact mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hw₀) (ha d e))
  have hb : (∑ d ∈ S, ∑ e ∈ S, t d e) ≤ 2 * L ^ 2 * ∑ d ∈ S, ∑ e ∈ S, a d e := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
    calc
      _ ≤ 1 * (2 * L ^ 2 * a d e) :=
        mul_le_mul (hc d e)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw d e) (by norm_num only))
            (ha d e))
          (mul_nonneg
            (mul_nonneg (by norm_num only)
              (mul_nonneg (complementLog_nonneg hV _) (complementLog_nonneg hV _)))
            (ha d e))
          zero_le_one
      _ = _ := one_mul _
  have hh := pow_le_pow_left₀ (Finset.sum_nonneg fun d _ ↦ Finset.sum_nonneg fun e _ ↦ ht d e) hb 2
  have hm := complement_error_mass_le D X
  change (∑ d ∈ S, ∑ e ∈ S, a d e) ^ 2 ≤ _ at hm
  simp_rw [mul_comm (((N _ _).sqrt : ℝ)) (2 ^ _ + 4)]
  change (∑ d ∈ S, ∑ e ∈ S, t d e) ^ 2 ≤ _
  rw [mul_pow] at hh
  exact
    hh.trans
      ((mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans_eq
        (by
          dsimp only [L, S]
          ring))

/-- The truncated reciprocal-square Möbius sum restricted to indices coprime
to the modulus. Multiplication by the totient density gives the coefficient
in the signed complementary-divisor main term. -/
noncomputable def coprimeSquareMobiusSum (k Y : ℕ) : ℝ :=
  ∑ j ∈ (Finset.Icc 1 Y).filter (fun j ↦ k.Coprime j),
    (ArithmeticFunction.moebius j : ℝ) / (j : ℝ) ^ 2

/-- Removing multiples of a new prime from the reciprocal-square Möbius sum
introduces a second copy with cutoff divided by that prime and weight `1 / p²`. -/
theorem coprime_square_adjoin_prime {k p : ℕ} (hp : p.Prime) (hkp : k.Coprime p) (Y : ℕ) :
    coprimeSquareMobiusSum (k * p) Y =
      coprimeSquareMobiusSum k Y + coprimeSquareMobiusSum (k * p) (Y / p) / (p : ℝ) ^ 2 := by
  let S := Finset.Icc 1 Y
  let K := S.filter (fun m ↦ k.Coprime m)
  let f (m : ℕ) := (ArithmeticFunction.moebius m : ℝ) / (m : ℝ) ^ 2
  have hs := Finset.sum_filter_add_sum_filter_not K (fun m ↦ p ∣ m) f
  have hn : K.filter (fun m ↦ ¬p ∣ m) = S.filter (fun m ↦ (k * p).Coprime m) := by
    ext m
    simp only [K, Finset.mem_filter, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd, and_assoc]
  have hd : K.filter (fun m ↦ p ∣ m) = (S.filter (fun m ↦ p ∣ m)).filter (fun m ↦ k.Coprime m) := by
    ext m
    simp only [K, Finset.mem_filter, and_comm, and_left_comm]
  have hm :
    ∑ m ∈ K.filter (fun m ↦ p ∣ m), f m =
      -(coprimeSquareMobiusSum (k * p) (Y / p) / (p : ℝ) ^ 2) := by
    rw [hd, Finset.sum_filter, sum_multiples_eq_quotient hp.pos, coprimeSquareMobiusSum,
      Finset.sum_div, ← Finset.sum_neg_distrib, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    have hc : k.Coprime (p * m) ↔ k.Coprime m := by
      rw [Nat.coprime_mul_iff_right]
      exact ⟨And.right, fun h ↦ ⟨hkp, h⟩⟩
    simp only [hc, f, moebius_mul_filter_coprime, Nat.coprime_mul_iff_left]
    by_cases hk : k.Coprime m <;> by_cases hpm : p.Coprime m
    · rw [ite_eq_left hk, ite_eq_left (And.intro hk hpm), ite_eq_left hpm,
        ArithmeticFunction.moebius_apply_prime hp, neg_one_mul, Int.cast_neg, Nat.cast_mul]
      simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
      ring
    · rw [ite_eq_left hk, ite_eq_right (fun h : _ ∧ _ ↦ hpm h.2), ite_eq_right hpm]
      simp only [Int.cast_zero, zero_div]
    · rw [ite_eq_right hk, ite_eq_right (fun h : _ ∧ _ ↦ hk h.1)]
    · rw [ite_eq_right hk, ite_eq_right (fun h : _ ∧ _ ↦ hk h.1)]
  rw [hn, hm] at hs
  change -_ + coprimeSquareMobiusSum (k * p) Y = coprimeSquareMobiusSum k Y at hs
  linarith only [hs]

/-- At a common cutoff at least the new prime, the finite Euler-factor
relation differs from the exact local factor by at most the reciprocal
of the shorter cutoff times the reciprocal prime square. -/
theorem coprime_square_local_error {k p Y : ℕ} (hp : p.Prime) (hkp : k.Coprime p) (hY : p ≤ Y) :
    |(1 - 1 / (p : ℝ) ^ 2) * coprimeSquareMobiusSum (k * p) Y - coprimeSquareMobiusSum k Y| ≤
      ((Y / p : ℕ) : ℝ)⁻¹ / (p : ℝ) ^ 2 := by
  have h := coprime_square_adjoin_prime hp hkp Y
  have ht := coprime_square_tail_le (k * p) (Nat.div_pos hY hp.pos) (Nat.div_le_self Y p)
  change |coprimeSquareMobiusSum (k * p) Y - coprimeSquareMobiusSum (k * p) (Y / p)| ≤ _ at ht
  have he :
    (1 - 1 / (p : ℝ) ^ 2) * coprimeSquareMobiusSum (k * p) Y - coprimeSquareMobiusSum k Y =
      (coprimeSquareMobiusSum (k * p) (Y / p) - coprimeSquareMobiusSum (k * p) Y) /
        (p : ℝ) ^ 2 := by
    rw [show
        coprimeSquareMobiusSum k Y =
          coprimeSquareMobiusSum (k * p) Y - coprimeSquareMobiusSum (k * p) (Y / p) / (p : ℝ) ^ 2
        by linarith only [h]]
    ring
  rw [he, abs_div, abs_of_nonneg (sq_nonneg (p : ℝ)), abs_sub_comm]
  exact div_le_div_of_nonneg_right ht (sq_nonneg _)

/-- Multiplying the reciprocal-square Möbius sum by all its local Euler
factors leaves the unrestricted sum, up to the sum of the individual
truncation errors. Every prime in the finite set must be at most the cutoff. -/
theorem coprime_square_product_error (P : Finset ℕ) (Y : ℕ) (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Y) :
    |(∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2)) * coprimeSquareMobiusSum (∏ p ∈ P, p) Y -
          coprimeSquareMobiusSum 1 Y| ≤
      ∑ p ∈ P, ((Y / p : ℕ) : ℝ)⁻¹ / (p : ℝ) ^ 2 := by
  induction P using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_mul, sub_self, abs_zero, Finset.sum_empty, le_refl]
  | @insert p P hp
    ih =>
    have hQ (q : ℕ) (hq : q ∈ P) := hP q (Finset.mem_insert_of_mem hq)
    obtain ⟨hpp, hpY⟩ := hP p (Finset.mem_insert_self p P)
    let A := ∏ q ∈ P, (1 - 1 / (q : ℝ) ^ 2)
    let k := ∏ q ∈ P, q
    have hkp : k.Coprime p :=
      Nat.Coprime.prod_left fun q hq ↦
        (Nat.coprime_primes (hQ q hq).1 hpp).mpr (fun he ↦ hp (he ▸ hq))
    have hpos (q : ℕ) (hq : q ∈ P) : 0 ≤ 1 - 1 / (q : ℝ) ^ 2 := by
      have hq₁ : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (hQ q hq).1.pos
      exact
        sub_nonneg.mpr ((div_le_one (pow_pos (zero_lt_one.trans_le hq₁) 2)).mpr (one_le_pow₀ hq₁))
    have hA : |A| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg hpos)]
      exact Finset.prod_le_one₀ hpos fun q _ ↦ sub_le_self _ (div_nonneg zero_le_one (sq_nonneg _))
    have hloc := coprime_square_local_error hpp hkp hpY
    have hprev := ih hQ
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Finset.sum_insert hp, Nat.mul_comm p]
    change |(1 - 1 / (p : ℝ) ^ 2) * A * coprimeSquareMobiusSum (k * p) Y - _| ≤ _
    calc
      _ =
          |A *
                ((1 - 1 / (p : ℝ) ^ 2) * coprimeSquareMobiusSum (k * p) Y -
                  coprimeSquareMobiusSum k Y) +
              (A * coprimeSquareMobiusSum k Y - coprimeSquareMobiusSum 1 Y)| :=
        by
        congr 1; ring
      _ ≤ _ :=
        (abs_add_le _ _).trans
          (add_le_add
            (by
              rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hA).trans hloc)
            hprev)

/-- For a positive modulus whose prime divisors do not exceed the cutoff,
the total local truncation error is bounded by twice their reciprocal sum
divided by the cutoff. Prime powers impose the same coprimality conditions. -/
theorem coprime_square_modulus_error {k Y : ℕ} (hk : 0 < k) (hY : ∀ p ∈ k.primeFactors, p ≤ Y) :
    |(∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) * coprimeSquareMobiusSum k Y -
          coprimeSquareMobiusSum 1 Y| ≤
      (∑ p ∈ k.primeFactors, 1 / (p : ℝ)) * (2 / (Y : ℝ)) := by
  have hc (j : ℕ) : (∏ p ∈ k.primeFactors, p).Coprime j ↔ k.Coprime j := by
    rw [Nat.coprime_prod_left_iff]
    constructor
    · intro h
      exact
        Nat.coprime_of_dvd fun p hp hpk ↦
          hp.coprime_iff_not_dvd.mp (h p (Nat.mem_primeFactors.mpr ⟨hp, hpk, hk.ne'⟩))
    · intro h p hp
      exact h.coprime_dvd_left (Nat.mem_primeFactors.mp hp).2.1
  have h :=
    coprime_square_product_error k.primeFactors Y
      (fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp, hY p hp⟩)
  simp only [coprimeSquareMobiusSum, hc] at h ⊢
  refine h.trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  have hp₀ := (Nat.prime_of_mem_primeFactors hp).pos
  have hq := Nat.div_pos (hY p hp) hp₀
  have hlt := Nat.lt_mul_div_succ Y hp₀
  have hy : (Y : ℝ) ≤ 2 * (p : ℝ) * ((Y / p : ℕ) : ℝ) := by
    have h₁ : Y ≤ p * (Y / p + 1) := hlt.le
    have h₂ := Nat.mul_le_mul_left p (Nat.add_le_add_left hq (Y / p))
    exact_mod_cast (show Y ≤ 2 * p * (Y / p) by nlinarith only [h₁, h₂])
  have hp' := Nat.cast_pos (α := ℝ).mpr hp₀
  have hq' := Nat.cast_pos (α := ℝ).mpr hq
  have hy' := Nat.cast_pos (α := ℝ).mpr (hp₀.trans_le (hY p hp))
  rw [← one_div]
  rw [div_div, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos hq' (sq_pos_of_pos hp')) (mul_pos hp' hy')]
  nlinarith only [mul_le_mul_of_nonneg_left hy hp'.le]

/-- The multiplicative local factor in the coprime squarefree density.
Each distinct prime divisor contributes its ratio to its successor. -/
noncomputable def squarefreeDensityFactor (k : ℕ) : ℝ :=
  ∏ p ∈ k.primeFactors, (p : ℝ) / (p + 1)

/-- Coprime moduli contribute disjoint prime factors to the density. -/
theorem squarefreeDensityFactor_mul {a b : ℕ} (hab : a.Coprime b) :
    squarefreeDensityFactor (a * b) = squarefreeDensityFactor a * squarefreeDensityFactor b := by
  rw [squarefreeDensityFactor, hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors]
  rfl

/-- Multiplying the local squarefree factor by the reciprocal-square Euler
product gives the totient density of a positive modulus. -/
private theorem densityFactor_euler {k : ℕ} (hk : 0 < k) :
    squarefreeDensityFactor k * (∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) =
      (k.totient : ℝ) / k := by
  have ht := congrArg (fun q : ℚ ↦ (q : ℝ)) (Nat.totient_eq_mul_prod_factors k)
  simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv] at ht
  rw [squarefreeDensityFactor, ← Finset.prod_mul_distrib, ht,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
  apply Finset.prod_congr rfl
  intro p hp
  have hp₀ := Nat.cast_pos (α := ℝ).mpr (Nat.prime_of_mem_primeFactors hp).pos
  rw [div_mul_eq_mul_div, div_eq_iff (Nat.cast_add_one_pos p).ne', one_div, ← inv_pow]
  linear_combination (1 - (p : ℝ)⁻¹) * (mul_inv_cancel₀ hp₀.ne')

/-- Approximate the actual density coefficient of the signed main term by
the unrestricted Möbius sum times its multiplicative local factor. The
finite-cutoff error is bounded by the reciprocal-prime sum divided by the cutoff. -/
theorem squarefree_density_local_approx {k Y : ℕ} (hk : 0 < k) (hY : ∀ p ∈ k.primeFactors, p ≤ Y) :
    |coprimeSquareMobiusSum k Y * ((k.totient : ℝ) / k) -
          squarefreeDensityFactor k * coprimeSquareMobiusSum 1 Y| ≤
      (∑ p ∈ k.primeFactors, 1 / (p : ℝ)) * (2 / (Y : ℝ)) := by
  let A := squarefreeDensityFactor k
  have hA : |A| ≤ 1 := by
    dsimp only [A, squarefreeDensityFactor]
    have hp (p : ℕ) : 0 ≤ (p : ℝ) / (p + 1) :=
      div_nonneg (Nat.cast_nonneg p) (Nat.cast_add_one_pos p).le
    rw [abs_of_nonneg (Finset.prod_nonneg (fun p _ ↦ hp p))]
    exact
      Finset.prod_le_one₀ (fun p _ ↦ hp p) fun p _ ↦
        (div_le_one (Nat.cast_add_one_pos p)).mpr (le_add_of_nonneg_right zero_le_one)
  rw [← densityFactor_euler hk, mul_left_comm, ← mul_sub, abs_mul]
  exact
    (mul_le_of_le_one_left (abs_nonneg _) hA).trans
      (by
        simpa only [mul_comm (coprimeSquareMobiusSum k Y) _] using
          coprime_square_modulus_error hk hY)

/-- For a pair below the common cutoff, the density at its complementary
modulus separates into one factor for each gcd-reduced divisor, up to the
explicit reciprocal-prime error. -/
theorem complement_density_factor_error {d e Y : ℕ} (hd : 0 < d) (he : 0 < e) (hdY : d ≤ Y)
    (heY : e ≤ Y) :
    let g := Nat.gcd d e
    let l := Nat.lcm d e
    let k := (l / d) * (l / e)
    |coprimeSquareMobiusSum k Y * ((k.totient : ℝ) / k) -
          (squarefreeDensityFactor (e / g) * squarefreeDensityFactor (d / g)) *
            coprimeSquareMobiusSum 1 Y| ≤
      (∑ p ∈ k.primeFactors, 1 / (p : ℝ)) * (2 / (Y : ℝ)) := by
  intro g l k
  have h₁ : l / d = e / g := by
    rw [show l = d * (e / g) by
        dsimp only [l, g]
        rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc d (Nat.gcd_dvd_right d e)]]
    exact Nat.mul_div_cancel_left _ hd
  have h₂ : l / e = d / g := by
    rw [show l = e * (d / g) by
        dsimp only [l, g]
        rw [Nat.lcm_eq_mul_div, Nat.mul_comm d e, Nat.mul_div_assoc e (Nat.gcd_dvd_left d e)]]
    exact Nat.mul_div_cancel_left _ he
  have hk : k = (e / g) * (d / g) := congrArg₂ (· * ·) h₁ h₂
  have hg := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left e hd)
  rw [← squarefreeDensityFactor_mul hg.symm, ← hk]
  apply squarefree_density_local_approx
  · rw [hk]
    exact
      Nat.mul_pos
        (Nat.div_pos (Nat.le_of_dvd he (Nat.gcd_dvd_right d e)) (Nat.gcd_pos_of_pos_left e hd))
        (Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d e)) (Nat.gcd_pos_of_pos_left e hd))
  · intro p hp
    have hpk := Nat.dvd_of_mem_primeFactors hp
    rw [hk] at hpk
    rcases (Nat.prime_of_mem_primeFactors hp).dvd_mul.mp hpk with h | h
    · exact (Nat.le_of_dvd he (h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d e)))).trans heY
    · exact (Nat.le_of_dvd hd (h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d e)))).trans hdY

/-- The absolutely convergent reciprocal-square Möbius series restricted to
indices coprime to a fixed modulus. Its totient-weighted value gives the exact
squarefree density used after removing the finite truncation. -/
noncomputable def coprimeSquareSeries (k : ℕ) : ℝ :=
  ∑' n : ℕ, if k.Coprime n then (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2 else 0

/-- The finite coprime Möbius sums tend to their reciprocal-square series
by absolute comparison with the convergent reciprocal-square series. -/
theorem tendsto_coprimeSquareMobiusSum (k : ℕ) :
    Filter.Tendsto (coprimeSquareMobiusSum k) Filter.atTop (nhds (coprimeSquareSeries k)) := by
  let f (n : ℕ) : ℝ := if k.Coprime n then (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2 else 0
  have hs : Summable f := by
    apply (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).of_norm_bounded
    intro n
    rw [Real.norm_eq_abs]
    dsimp only [f]
    split
    · rw [abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
      have hm : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      exact div_le_div_of_nonneg_right hm (sq_nonneg _)
    · rw [abs_zero]
      exact div_nonneg zero_le_one (sq_nonneg _)
  have hshift : Filter.Tendsto (fun n : ℕ ↦ n + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ Nat.le_succ n) Filter.tendsto_id
  refine (hs.hasSum.tendsto_sum_nat.comp hshift).congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  change (∑ j ∈ Finset.range (n + 1), f j) = _
  rw [coprimeSquareMobiusSum, Finset.sum_filter, ← Finset.Ico_add_one_right_eq_Icc]
  change _ = ∑ j ∈ Finset.Ico 1 (n + 1), f j
  rw [Finset.sum_Ico_eq_sub f (show 1 ≤ n + 1 from Nat.succ_le_succ (Nat.zero_le n)),
    Finset.sum_range_one]
  simp only [f, Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), div_zero, ite_self, sub_zero]

/-- After passing to the limit, the squarefree density at every positive
modulus is exactly the unrestricted density times the product of its local
factors. The finite reciprocal-prime error tends to zero for each fixed modulus. -/
theorem coprime_square_density_exact {k : ℕ} (hk : 0 < k) :
    coprimeSquareSeries k * ((k.totient : ℝ) / k) =
      squarefreeDensityFactor k * coprimeSquareSeries 1 := by
  have hh :=
    (((tendsto_coprimeSquareMobiusSum k).mul_const ((k.totient : ℝ) / k)).sub
        ((tendsto_coprimeSquareMobiusSum 1).const_mul (squarefreeDensityFactor k))).abs
  let A := ∑ p ∈ k.primeFactors, 1 / (p : ℝ)
  have hz : Filter.Tendsto (fun Y : ℕ ↦ A * (2 / (Y : ℝ))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul A
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto hh hz ?_
  filter_upwards [Filter.eventually_ge_atTop k] with Y hY
  exact
    squarefree_density_local_approx hk fun p hp ↦
      (Nat.le_of_dvd hk (Nat.dvd_of_mem_primeFactors hp)).trans hY

/-- Sum the signed complementary-divisor logarithmic weights with a density
coefficient depending on the reduced modulus. This finite sum is used both
at a finite density cutoff and at its limit. -/
noncomputable def cutoffDensityForm (V X : ℕ) (C : ℕ → ℝ) : ℝ :=
  let D := Finset.Icc 1 (X / V)
  let l (d e : ℕ) := Nat.lcm d e
  let k (d e : ℕ) := (l d e / d) * (l d e / e)
  let N (d e : ℕ) := X / l d e
  let w (d e m : ℕ) := complementLog V (l d e * m / d) * complementLog V (l d e * m / e)
  let c (d e : ℕ) :=
    (ArithmeticFunction.moebius (l d e / d) : ℝ) * ArithmeticFunction.moebius (l d e / e)
  ∑ d ∈ D, ∑ e ∈ D, c d e * (C (k d e) * ∑ m ∈ Finset.Icc 1 (N d e), w d e m)

/-- The signed density main term of the complementary-divisor expansion.
For a summation length `X`, upper cutoff `V`, and common squarefree-density
cutoff `Y`, each lcm pair carries its Möbius sign and its two logarithms. -/
noncomputable def cutoffDensityMain (V X Y : ℕ) : ℝ :=
  cutoffDensityForm V X fun q ↦ coprimeSquareMobiusSum q Y * ((q.totient : ℝ) / q)

/-- At fixed summation length and cutoff, the signed main term converges to
the form with multiplicative density coefficients. Both divisor sums are finite. -/
theorem tendsto_cutoffDensityMain (V X : ℕ) :
    Filter.Tendsto (cutoffDensityMain V X) Filter.atTop
      (nhds
        (cutoffDensityForm V X (fun q ↦ squarefreeDensityFactor q * coprimeSquareSeries 1))) := by
  unfold cutoffDensityMain cutoffDensityForm
  dsimp only
  apply tendsto_finsetSum
  intro d hd
  apply tendsto_finsetSum
  intro e he
  have hl := Nat.lcm_pos (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he).1
  have hk :=
    Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hl (Nat.dvd_lcm_left d e)) (Finset.mem_Icc.mp hd).1)
      (Nat.div_pos (Nat.le_of_dvd hl (Nat.dvd_lcm_right d e)) (Finset.mem_Icc.mp he).1)
  rw [← coprime_square_density_exact hk]
  exact tendsto_const_nhds.mul (((tendsto_coprimeSquareMobiusSum _).mul_const _).mul_const _)

/-- The discrepancy between the exact remainder moment and its signed density
main term has an explicit bound in the two cutoffs and the harmonic sum.
Combine the pairwise density approximation with the terminal error estimate. -/
theorem cutoff_density_discrepancy {V X : ℕ} (hV : 0 < V) (hVX : V ≤ X) (Y : ℕ) (hY : X.sqrt ≤ Y) :
    let D := X / V
    |(∑ n ∈ Finset.Icc 1 X,
            ((∑ d ∈ n.divisors, logMobiusWeight V d) -
                (ArithmeticFunction.vonMangoldt n + (if n = 1 then Real.log V else 0))) ^
              2) -
          cutoffDensityMain V X Y| ≤
      Real.sqrt
        (100 * Real.log ((X : ℝ) / V) ^ 4 * (D : ℝ) ^ 2 * X *
          (∑ j ∈ Finset.Icc 1 D, 1 / (j : ℝ)) ^ 9) := by
  intro D
  exact
    (cutoff_square_density_error hV X Y hY).trans
      (Real.le_sqrt_of_sq_le (terminal_pair_errors_sq_le hV hVX))

/-- Whenever the explicit complementary-divisor error budget fits within the
length, the remainder moment is at most its signed density main term plus `X`. -/
theorem cutoff_square_le_main_add {V X : ℕ} (hV : 0 < V) (hVX : V ≤ X) (Y : ℕ) (hY : X.sqrt ≤ Y)
    (hbudget :
      100 * Real.log ((X : ℝ) / V) ^ 4 * ((X / V : ℕ) : ℝ) ^ 2 *
          (∑ j ∈ Finset.Icc 1 (X / V), 1 / (j : ℝ)) ^ 9 ≤
        X) :
    (∑ n ∈ Finset.Icc 1 X,
        ((∑ d ∈ n.divisors, logMobiusWeight V d) -
            (ArithmeticFunction.vonMangoldt n + (if n = 1 then Real.log V else 0))) ^
          2) ≤
      cutoffDensityMain V X Y + X := by
  have h := cutoff_density_discrepancy hV hVX Y hY
  dsimp only at h
  have hb := mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg X)
  rw [mul_right_comm _ _ (X : ℝ), ← pow_two] at hb
  have hu := (le_abs_self _).trans (h.trans ((Real.sqrt_le_iff).mpr ⟨Nat.cast_nonneg X, hb⟩))
  linarith only [hu]

/-- Above any fixed power strictly larger than the square root of the length,
the harmonic and logarithmic losses in the complementary error budget are
eventually absorbed uniformly in the upper cutoff. -/
private theorem eventually_cutoff_square_budget {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop,
      ∀ V : ℕ,
        0 < V →
          V ≤ X →
          (X : ℝ) ^ (1 / 2 + ε) ≤ V →
          100 * Real.log ((X : ℝ) / V) ^ 4 * ((X / V : ℕ) : ℝ) ^ 2 *
              (∑ j ∈ Finset.Icc 1 (X / V), 1 / (j : ℝ)) ^ 9 ≤
            X := by
  have h :=
    Analysis.eventually_mul_one_add_log_pow_lt_rpow (by norm_num only : (0 : ℝ) ≤ 100)
      (add_pos hε hε) 13
  filter_upwards [Filter.Tendsto.eventually tendsto_natCast_atTop_atTop h] with X hx
  intro V hV hVX hv
  let D := X / V
  have hp := Nat.cast_pos (α := ℝ).mpr hV
  have hxp := hp.trans_le (Nat.cast_le.mpr hVX)
  have hd : 0 < D := Nat.div_pos hVX hV
  let L := 1 + Real.log X
  have hl : 0 ≤ Real.log ((X : ℝ) / V) :=
    Real.log_nonneg ((one_le_div hp).mpr (Nat.cast_le.mpr hVX))
  have hlog : Real.log ((X : ℝ) / V) ≤ L := by
    rw [Real.log_div hxp.ne' hp.ne']
    have hv₀ := Real.log_nonneg (Nat.one_le_cast.mpr hV)
    dsimp only [L]
    linarith only [hv₀]
  have hH : (∑ j ∈ Finset.Icc 1 D, 1 / (j : ℝ)) ≤ L := by
    have hh := harmonic_le_one_add_log D
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
    simp only [one_div]
    exact
      hh.trans
        (add_le_add_right
          (Real.log_le_log (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr (Nat.div_le_self X V))) 1)
  have hD : (D : ℝ) ≤ (X : ℝ) ^ (1 / 2 - ε) := by
    refine (Nat.cast_div_le (m := X) (n := V)).trans ?_
    apply (div_le_iff₀ hp).mpr
    calc
      (X : ℝ) = (X : ℝ) ^ (1 / 2 - ε) * (X : ℝ) ^ (1 / 2 + ε) := by
        rw [← Real.rpow_add hxp, show (1 / 2 - ε) + (1 / 2 + ε) = (1 : ℝ) by ring, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg hxp.le _)
  have hprod :=
    mul_le_mul (pow_le_pow_left₀ hl hlog 4) (pow_le_pow_left₀ (harmonicPrefix_nonneg D) hH 9)
      (pow_nonneg (harmonicPrefix_nonneg D) 9) (pow_nonneg (hl.trans hlog) 4)
  change 100 * _ * (D : ℝ) ^ 2 * _ ≤ _
  calc
    _ ≤ (100 * L ^ 13) * (D : ℝ) ^ 2 := by
      have hb := mul_le_mul_of_nonneg_right hprod (sq_nonneg (D : ℝ))
      dsimp only [D] at hb ⊢
      linarith only [hb]
    _ ≤ (X : ℝ) ^ (ε + ε) * ((X : ℝ) ^ (1 / 2 - ε)) ^ 2 :=
      mul_le_mul hx.le (pow_le_pow_left₀ (Nat.cast_nonneg D) hD 2) (sq_nonneg _)
        (Real.rpow_nonneg hxp.le _)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxp.le, ← Real.rpow_add hxp,
        show ε + ε + (1 / 2 - ε) * (2 : ℕ) = (1 : ℝ) by
          push_cast; ring,
        Real.rpow_one]

/-- For each fixed positive power margin above the square root, the switched
remainder moment is eventually bounded by its signed main term plus the length,
uniformly for every eligible upper cutoff and density truncation. -/
theorem eventually_cutoff_square_le_main {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop,
      ∀ V Y : ℕ,
        0 < V →
          V ≤ X →
          (X : ℝ) ^ (1 / 2 + ε) ≤ V →
          X.sqrt ≤ Y →
          (∑ n ∈ Finset.Icc 1 X,
              ((∑ d ∈ n.divisors, logMobiusWeight V d) -
                  (ArithmeticFunction.vonMangoldt n + (if n = 1 then Real.log V else 0))) ^
                2) ≤
            cutoffDensityMain V X Y + X := by
  filter_upwards [eventually_cutoff_square_budget hε] with X hX
  intro V Y hV hVX hv hY
  exact cutoff_square_le_main_add hV hVX Y hY (hX V hV hVX hv)

/-- The explicit discrepancy estimate persists after removing the density
cutoff. The resulting signed main term uses only the multiplicative local
factors and the single unrestricted reciprocal-square Möbius series. -/
theorem cutoff_density_limit_discrepancy {V X : ℕ} (hV : 0 < V) (hVX : V ≤ X) :
    let D := X / V
    |(∑ n ∈ Finset.Icc 1 X,
            ((∑ d ∈ n.divisors, logMobiusWeight V d) -
                (ArithmeticFunction.vonMangoldt n + (if n = 1 then Real.log V else 0))) ^
              2) -
          cutoffDensityForm V X (fun q ↦ squarefreeDensityFactor q * coprimeSquareSeries 1)| ≤
      Real.sqrt
        (100 * Real.log ((X : ℝ) / V) ^ 4 * (D : ℝ) ^ 2 * X *
          (∑ j ∈ Finset.Icc 1 D, 1 / (j : ℝ)) ^ 9) := by
  intro D
  apply le_of_tendsto (tendsto_const_nhds.sub (tendsto_cutoffDensityMain V X)).abs
  filter_upwards [Filter.eventually_ge_atTop X.sqrt] with Y hY
  exact cutoff_density_discrepancy hV hVX Y hY

/-- For a positive integer, expand its local squarefree density factor as a
divisor sum. The unsigned smoothing coefficient is the product of the reciprocals
of the successors of the distinct prime factors of the divisor. -/
theorem densityFactor_eq_divisor_sum {n : ℕ} (hn : 0 < n) :
    squarefreeDensityFactor n =
      ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℝ) * ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) + 1)) := by
  let f := ArithmeticFunction.prodPrimeFactors (fun p ↦ 1 / ((p : ℝ) + 1))
  have h :=
    ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub f
      (ArithmeticFunction.IsMultiplicative.prodPrimeFactors _) hn.ne'
  calc
    _ = ∏ p ∈ n.primeFactors, (1 - f p) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      dsimp only [f]
      rw [ArithmeticFunction.prodPrimeFactors_apply hpp.ne_zero, hpp.primeFactors,
        Finset.prod_singleton]
      rw [one_sub_div (Nat.cast_add_one_pos p).ne', add_sub_cancel_right]
    _ = _ :=
      h.trans
        (Finset.sum_congr rfl fun d hd ↦ by
          dsimp only [f]
          rw [ArithmeticFunction.prodPrimeFactors_apply (Nat.pos_of_mem_divisors hd).ne'])

/-- Multiplying the divisor expansion by the Möbius sign leaves a coprime
Möbius weight on the complementary divisor. The outer divisor carries a
nonnegative squarefree coefficient, including when the index has square factors. -/
theorem moebius_densityFactor_eq_sum {n : ℕ} (hn : 0 < n) :
    (ArithmeticFunction.moebius n : ℝ) * squarefreeDensityFactor n =
      ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℝ) ^ 2 * (∏ p ∈ d.primeFactors, (1 / ((p : ℝ) + 1))) *
          (if d.Coprime (n / d) then (ArithmeticFunction.moebius (n / d) : ℝ) else 0) := by
  rw [densityFactor_eq_divisor_sum hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hm := moebius_mul_filter_coprime d (n / d)
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)] at hm
  by_cases hc : d.Coprime (n / d)
  · rw [ite_eq_left hc] at hm ⊢
    rw [hm, Int.cast_mul]
    ring
  · rw [ite_eq_right hc] at hm ⊢
    rw [hm, Int.cast_zero, zero_mul, mul_zero]

/-- For an arbitrary real weight, sum the signed density expansion by its
outer divisor first. Each inner sum is now an ordinary coprime Möbius sum up
to the quotient cutoff, ready for logarithmic smoothing. -/
theorem sum_moebius_density_reindex (X : ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ) * squarefreeDensityFactor n * w n) =
      ∑ d ∈ Finset.Icc 1 X,
        ((ArithmeticFunction.moebius d : ℝ) ^ 2 * ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) + 1))) *
          ∑ m ∈ (Finset.Icc 1 (X / d)).filter (fun m ↦ d.Coprime m),
            (ArithmeticFunction.moebius m : ℝ) * w (d * m) := by
  let S := Finset.Icc 1 X
  let a (d : ℕ) :=
    (ArithmeticFunction.moebius d : ℝ) ^ 2 * ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) + 1))
  let f (d n : ℕ) :=
    a d * (if d.Coprime (n / d) then (ArithmeticFunction.moebius (n / d) : ℝ) else 0) * w n
  have he (n : ℕ) (hn : n ∈ S) : n.divisors = S.filter (fun d ↦ d ∣ n) := by
    obtain ⟨h₀, hnX⟩ := Finset.mem_Icc.mp hn
    ext d
    constructor
    · intro hd
      have hdn := Nat.dvd_of_mem_divisors hd
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd h₀ hdn).trans hnX⟩, hdn⟩
    · intro hd
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, ne_of_gt h₀⟩
  calc
    _ = ∑ n ∈ S, ∑ d ∈ S, if d ∣ n then f d n else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [moebius_densityFactor_eq_sum (Finset.mem_Icc.mp hn).1, Finset.sum_mul, he n hn, ←
        Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      have h₀ := (Finset.mem_Icc.mp hd).1
      rw [← Finset.sum_filter, sum_multiples_eq_quotient h₀, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      dsimp only [f, a]
      rw [Nat.mul_div_cancel_left _ h₀]
      by_cases hc : d.Coprime m
      · simp only [ite_eq_left hc, mul_assoc]
      · simp only [ite_eq_right hc, mul_zero, zero_mul]

/-- The logarithmically smoothed reciprocal sum of the signed density factors
is an average of the coprime logarithmic Möbius sums. The weight at divisor
`d` includes the reciprocal divisor and its nonnegative local coefficient. -/
theorem density_log_sum_eq_real (x : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * squarefreeDensityFactor n *
          (1 / (n : ℝ) * Real.log (x / n))) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
        ((ArithmeticFunction.moebius d : ℝ) ^ 2 * ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) + 1))) *
          ((1 / (d : ℝ)) * coprimeLogMobiusSum d (x / d)) := by
  rw [sum_moebius_density_reindex]
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  rw [coprimeLogMobiusSum, Nat.floor_div_natCast, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Nat.cast_mul, div_div, mul_comm (d : ℝ) (m : ℝ)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- At an integer cutoff the real-scale decomposition uses exactly the positive
indices through that integer. -/
theorem density_log_sum_eq (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X,
        (ArithmeticFunction.moebius n : ℝ) * squarefreeDensityFactor n *
          (1 / (n : ℝ) * Real.log ((X : ℝ) / n))) =
      ∑ d ∈ Finset.Icc 1 X,
        ((ArithmeticFunction.moebius d : ℝ) ^ 2 * ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) + 1))) *
          ((1 / (d : ℝ)) * coprimeLogMobiusSum d ((X : ℝ) / d)) := by
  simpa only [Nat.floor_natCast] using density_log_sum_eq_real (X : ℝ)

/-- For every cutoff, the logarithmically smoothed reciprocal sum of the
density-weighted Möbius function has absolute value at most twenty. On
squarefree outer divisors the local product costs at most the reciprocal
divisor, so the coprime logarithmic bound sums against the totient mass. -/
theorem abs_density_log_sum_le (x : ℝ) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (ArithmeticFunction.moebius n : ℝ) * squarefreeDensityFactor n *
            (1 / (n : ℝ) * Real.log (x / n))| ≤
      20 := by
  rw [density_log_sum_eq_real]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, if Squarefree d then 5 * (1 / ((d : ℝ) * d.totient)) else 0 := by
      apply Finset.sum_le_sum
      intro d hd
      by_cases hs : Squarefree d
      · have hp := Nat.cast_pos (α := ℝ).mpr (Finset.mem_Icc.mp hd).1
        have hrec (p : ℕ) : 0 ≤ 1 / ((p : ℝ) + 1) := one_div_nonneg.mpr (Nat.cast_add_one_pos p).le
        have hprod : (∏ p ∈ d.primeFactors, 1 / ((p : ℝ) + 1)) ≤ 1 / (d : ℝ) := by
          calc
            _ ≤ ∏ p ∈ d.primeFactors, 1 / (p : ℝ) := by
              apply Finset.prod_le_prod₀ (fun p _ ↦ hrec p)
              intro p hpd
              exact
                one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hpd).pos)
                  (le_add_of_nonneg_right zero_le_one)
            _ = _ := by
              simp only [one_div, Finset.prod_inv_distrib]
              congr 1
              simpa only [Nat.cast_prod] using
                congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree hs)
        have hpos : 0 ≤ ∏ p ∈ d.primeFactors, 1 / ((p : ℝ) + 1) :=
          Finset.prod_nonneg fun p _ ↦ hrec p
        rw [ite_eq_left hs, ← Int.cast_pow, ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs,
          Int.cast_one, one_mul, abs_mul, abs_mul, abs_of_nonneg hpos,
          abs_of_nonneg (one_div_nonneg.mpr hp.le)]
        have hb :=
          mul_le_mul_of_nonneg_left (abs_coprimeLogMobius_le d hs (x / d))
            (one_div_nonneg.mpr hp.le)
        refine
          (mul_le_mul hprod hb (mul_nonneg (one_div_nonneg.mpr hp.le) (abs_nonneg _))
                (one_div_nonneg.mpr hp.le)).trans_eq
            ?_
        rw [mul_left_comm (1 / (d : ℝ)) 5, ← mul_div_assoc, one_div_mul_cancel hp.ne', ← div_div]
        ring
      · simp only [ite_eq_right hs, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs,
          Int.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, abs_zero, le_refl]
    _ ≤ _ := by
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      linarith only [squarefree_recip_totient_mass_le ⌊x⌋₊]

/-- The reciprocal logarithmic sum of the signed local density factors
restricted to indices coprime to the modulus. -/
noncomputable def densityLogSum (k : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun m ↦ k.Coprime m),
    (ArithmeticFunction.moebius m : ℝ) * squarefreeDensityFactor m *
      (1 / (m : ℝ) * Real.log (t / m))

/-- Adjoining a new prime replaces the omitted multiples by a copy at
scale `t / p`, with the additional density factor giving denominator `p + 1`. -/
theorem densityLogSum_adjoin_prime {k p : ℕ} (hp : p.Prime) (hkp : k.Coprime p) (t : ℝ) :
    densityLogSum (k * p) t =
      densityLogSum k t + densityLogSum (k * p) (t / p) / ((p : ℝ) + 1) := by
  let S := Finset.Icc 1 ⌊t⌋₊
  let f (m : ℕ) : ℝ :=
    (ArithmeticFunction.moebius m : ℝ) * squarefreeDensityFactor m *
      (1 / (m : ℝ) * Real.log (t / m))
  let K := S.filter (fun m ↦ k.Coprime m)
  have hsplit := Finset.sum_filter_add_sum_filter_not K (fun m ↦ p ∣ m) f
  have hnon : K.filter (fun m ↦ ¬p ∣ m) = S.filter (fun m ↦ (k * p).Coprime m) := by
    ext m
    simp only [K, Finset.mem_filter, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd, and_assoc]
  have hmul :
    K.filter (fun m ↦ p ∣ m) = (S.filter (fun m ↦ p ∣ m)).filter (fun m ↦ k.Coprime m) := by
    ext m
    simp only [K, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have hmultiples :
    ∑ m ∈ K.filter (fun m ↦ p ∣ m), f m = -(densityLogSum (k * p) (t / p) / ((p : ℝ) + 1)) := by
    rw [hmul, Finset.sum_filter, sum_multiples_eq_quotient hp.pos, densityLogSum,
      Nat.floor_div_natCast, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    have hc : k.Coprime (p * m) ↔ k.Coprime m := by
      rw [Nat.coprime_mul_iff_right]
      exact ⟨And.right, fun h ↦ ⟨hkp, h⟩⟩
    simp only [hc, f, moebius_mul_filter_coprime, Nat.coprime_mul_iff_left]
    by_cases hk : k.Coprime m <;> by_cases hm : p.Coprime m
    · rw [ite_eq_left hk, ite_eq_left (And.intro hk hm), ite_eq_left hm,
        ArithmeticFunction.moebius_apply_prime hp, neg_one_mul, Int.cast_neg, Nat.cast_mul]
      rw [squarefreeDensityFactor_mul hm]
      have hfp : squarefreeDensityFactor p = (p : ℝ) / (p + 1) := by
        rw [squarefreeDensityFactor, hp.primeFactors, Finset.prod_singleton]
      rw [hfp]
      simp only [div_eq_mul_inv, mul_inv_rev]
      have hlog :
        Real.log (t * ((m : ℝ)⁻¹ * (p : ℝ)⁻¹)) = Real.log (t * (p : ℝ)⁻¹ * (m : ℝ)⁻¹) := by
        congr 1; ring
      rw [hlog]
      have hcancel := mul_inv_cancel₀ (Nat.cast_pos.mpr hp.pos : (0 : ℝ) < p).ne'
      linear_combination
        -(ArithmeticFunction.moebius m : ℝ) * ((p : ℝ) + 1)⁻¹ * squarefreeDensityFactor m *
          (m : ℝ)⁻¹ *
          Real.log (t * (p : ℝ)⁻¹ * (m : ℝ)⁻¹) *
          hcancel
    · rw [ite_eq_left hk, ite_eq_right (fun h : _ ∧ _ ↦ hm h.2), ite_eq_right hm]
      simp only [Int.cast_zero, zero_mul]
    · rw [ite_eq_right hk, ite_eq_right (fun h : _ ∧ _ ↦ hk h.1)]
    · rw [ite_eq_right hk, ite_eq_right (fun h : _ ∧ _ ↦ hk h.1)]
  rw [hnon, hmultiples] at hsplit
  change
    -(densityLogSum (k * p) (t / p) / ((p : ℝ) + 1)) + densityLogSum (k * p) t =
      densityLogSum k t at hsplit
  linarith only [hsplit]

/-- Removing a new prime from the allowed indices increases a uniform
bound by at most `(p+1)/p`. Iterate the scale recurrence by induction
on the floor, with the empty sum as its base case. -/
private theorem densityLogSum_adjoin_le {k p : ℕ} (hp : p.Prime) (hkp : k.Coprime p) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ t, |densityLogSum k t| ≤ B) (t : ℝ) :
    |densityLogSum (k * p) t| ≤ B * (((p : ℝ) + 1) / p) := by
  have hp₀ := Nat.cast_pos (α := ℝ).mpr hp.pos
  let M := B * (((p : ℝ) + 1) / p)
  have hp₁ := Nat.cast_add_one_pos (α := ℝ) p
  have hM : 0 ≤ M := mul_nonneg hB (div_nonneg hp₁.le hp₀.le)
  have he : B + M / ((p : ℝ) + 1) = M := by
    dsimp only [M]
    rw [← mul_div_assoc, div_right_comm, mul_div_cancel_right₀ _ hp₁.ne', mul_add, add_div,
      mul_div_cancel_right₀ _ hp₀.ne', mul_one]
  suffices h : ∀ N : ℕ, ∀ u : ℝ, ⌊u⌋₊ = N → |densityLogSum (k * p) u| ≤ M from h _ t rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro u hu
    by_cases hz : N = 0
    · rw [densityLogSum, hu, hz, Finset.Icc_eq_empty (by decide : ¬1 ≤ 0), Finset.filter_empty,
        Finset.sum_empty, abs_zero]
      exact hM
    · have hlt : ⌊u / p⌋₊ < N := by
        rw [Nat.floor_div_natCast, hu]
        exact Nat.div_lt_self (Nat.pos_of_ne_zero hz) hp.one_lt
      rw [densityLogSum_adjoin_prime hp hkp]
      refine (abs_add_le _ _).trans ((add_le_add (hb u) ?_).trans_eq he)
      rw [abs_div, abs_of_pos hp₁]
      exact div_le_div_of_nonneg_right (ih _ hlt _ rfl) hp₁.le

/-- At any squarefree modulus, the coprime density-weighted logarithmic
sum is bounded by twenty divided by its multiplicative density factor. -/
theorem abs_densityLogSum_le (k : ℕ) (hk : Squarefree k) (t : ℝ) :
    |densityLogSum k t| ≤ 20 / squarefreeDensityFactor k := by
  revert hk t
  induction k using induction_on_primes with
  | zero => exact fun h ↦ (not_squarefree_zero h).elim
  | one =>
    intro _ t
    have he := Finset.filter_true_of_mem (s := Finset.Icc 1 ⌊t⌋₊) (fun m _ ↦ Nat.coprime_one_left m)
    simpa only [densityLogSum, he, squarefreeDensityFactor, Nat.primeFactors_one, Finset.prod_empty,
      div_one] using abs_density_log_sum_le t
  | prime_mul p k hp ih =>
    intro hs t
    have hc := (Nat.coprime_iff_isRelPrime.mpr (IsRelPrime.of_squarefree_mul hs)).symm
    have hf : 0 ≤ squarefreeDensityFactor k :=
      Finset.prod_nonneg fun q _ ↦ div_nonneg (Nat.cast_nonneg q) (Nat.cast_add_one_pos q).le
    have hb :=
      densityLogSum_adjoin_le hp hc (div_nonneg (by norm_num only) hf) (ih hs.of_mul_right) t
    rw [Nat.mul_comm p k, squarefreeDensityFactor_mul hc]
    have he : squarefreeDensityFactor p = (p : ℝ) / (p + 1) := by
      rw [squarefreeDensityFactor, hp.primeFactors, Finset.prod_singleton]
    rw [he]
    refine hb.trans_eq ?_
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring

/-- Expand the coprimality restriction on a rectangular bilinear sum over
positive indices. Möbius inversion on the gcd separates the two sums over
multiples of each common divisor, bounded by the first side length. -/
theorem coprime_bilinear_eq (A B : ℕ) (f g : ℕ → ℝ) :
    (∑ a ∈ Finset.Icc 1 A, f a * ∑ b ∈ (Finset.Icc 1 B).filter (fun b ↦ a.Coprime b), g b) =
      ∑ r ∈ Finset.Icc 1 A,
        (ArithmeticFunction.moebius r : ℝ) * (∑ a ∈ (Finset.Icc 1 A).filter (fun a ↦ r ∣ a), f a) *
          ∑ b ∈ (Finset.Icc 1 B).filter (fun b ↦ r ∣ b), g b := by
  let S := Finset.Icc 1 A
  let T := Finset.Icc 1 B
  let h (r a b : ℕ) :=
    (ArithmeticFunction.moebius r : ℝ) * (if r ∣ a then f a else 0) * (if r ∣ b then g b else 0)
  have hp (a b : ℕ) (ha : a ∈ S) : (if a.Coprime b then f a * g b else 0) = ∑ r ∈ S, h r a b := by
    have he : S.filter (fun r ↦ r ∣ a ∧ r ∣ b) = (a.gcd b).divisors := by
      ext r
      constructor
      · intro hr
        obtain ⟨_, hra, hrb⟩ := Finset.mem_filter.mp hr
        exact
          Nat.mem_divisors.mpr
            ⟨Nat.dvd_gcd hra hrb, (Nat.gcd_pos_of_pos_left b (Finset.mem_Icc.mp ha).1).ne'⟩
      · intro hr
        obtain ⟨hra, hrb⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hr)
        exact
          Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr
                ⟨Nat.pos_of_mem_divisors hr,
                  (Nat.le_of_dvd (Finset.mem_Icc.mp ha).1 hra).trans (Finset.mem_Icc.mp ha).2⟩,
              hra, hrb⟩
    have hh (r : ℕ) :
      h r a b = if r ∣ a ∧ r ∣ b then (ArithmeticFunction.moebius r : ℝ) * (f a * g b) else 0 := by
      by_cases h₁ : r ∣ a <;> by_cases h₂ : r ∣ b <;>
        simp only [h, h₁, h₂, and_self, and_false, false_and, ite_true, ite_false, mul_zero,
          zero_mul, mul_assoc]
    simp only [hh, ← Finset.sum_filter, he, ← Finset.sum_mul, sum_moebius_divisor_real,
      ArithmeticFunction.one_apply, Nat.Coprime, ite_mul, one_mul, zero_mul]
  calc
    _ = ∑ a ∈ S, ∑ b ∈ T, ∑ r ∈ S, h r a b := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [mul_ite, mul_zero, hp a b ha]
    _ = _ := by
      simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := S) (t := T)]
      have hb (b : ℕ) : (∑ a ∈ S, ∑ r ∈ S, h r a b) = ∑ r ∈ S, ∑ a ∈ S, h r a b := Finset.sum_comm
      simp only [hb]
      rw [Finset.sum_comm (s := T) (t := S)]

/-- The density-weighted logarithmic coefficient at `n` for scale `x`.
It is summed over positive indices up to the floor of the scale. -/
noncomputable def densityLogWeight (x : ℝ) (n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n : ℝ) * squarefreeDensityFactor n * (1 / (n : ℝ) * Real.log (x / n))

/-- On multiples of a positive divisor, the smoothed sum factors through
the coprime sum at the quotient scale. Its absolute value costs at most
twenty divided by the divisor, also when the divisor is not squarefree. -/
theorem density_log_multiples_le {r : ℕ} (hr : 0 < r) (x : ℝ) :
    |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ r ∣ n), densityLogWeight x n| ≤ 20 / r := by
  have hfac :
    (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ r ∣ n), densityLogWeight x n) =
      ((ArithmeticFunction.moebius r : ℝ) * squarefreeDensityFactor r / r) *
        densityLogSum r (x / r) := by
    rw [sum_multiples_eq_quotient hr, densityLogSum, Nat.floor_div_natCast, Finset.sum_filter,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [densityLogWeight, moebius_mul_filter_coprime]
    by_cases hc : r.Coprime m
    · rw [ite_eq_left hc, ite_eq_left hc, squarefreeDensityFactor_mul hc, Int.cast_mul,
        Nat.cast_mul, div_div]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · rw [ite_eq_right hc, ite_eq_right hc, Int.cast_zero, zero_mul, zero_mul, mul_zero]
  rw [hfac]
  have hp := Nat.cast_pos (α := ℝ).mpr hr
  have hf : 0 < squarefreeDensityFactor r :=
    Finset.prod_pos fun p h ↦
      div_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors h).pos) (Nat.cast_add_one_pos p)
  by_cases hs : Squarefree r
  · rw [abs_mul, abs_div, abs_mul, ← Int.cast_abs,
      ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs, Int.cast_one, one_mul, abs_of_pos hf,
      abs_of_pos hp]
    refine
      (mul_le_mul_of_nonneg_left (abs_densityLogSum_le r hs _) (div_nonneg hf.le hp.le)).trans_eq ?_
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hf.ne']
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs, Int.cast_zero, zero_mul, zero_div,
      zero_mul, abs_zero]
    exact div_nonneg (by norm_num only) hp.le

/-- The coprime rectangular logarithmic sum has absolute value at most
eight hundred independently of both real scales. Invert coprimality on the
gcd and use the reciprocal-square bound for the two sums over multiples. -/
theorem abs_coprime_density_rectangle_le (x y : ℝ) :
    |∑ a ∈ Finset.Icc 1 ⌊x⌋₊,
          densityLogWeight x a *
            ∑ b ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun b ↦ a.Coprime b), densityLogWeight y b| ≤
      800 := by
  rw [coprime_bilinear_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 ⌊x⌋₊, 400 * ((r : ℝ) ^ 2)⁻¹ := by
      apply Finset.sum_le_sum
      intro r hr
      have hr₀ := (Finset.mem_Icc.mp hr).1
      have hm : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
      rw [abs_mul, abs_mul]
      refine
        (mul_le_mul
              ((mul_le_of_le_one_left (abs_nonneg _) hm).trans (density_log_multiples_le hr₀ x))
              (density_log_multiples_le hr₀ y) (abs_nonneg _)
              (div_nonneg (by norm_num only) (Nat.cast_nonneg r))).trans_eq
          ?_
      simp only [div_eq_mul_inv]
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hh := sum_Ioo_inv_sq_le (α := ℝ) 0 (⌊x⌋₊ + 1)
      rw [Finset.Ioo_add_one_right_eq_Ioc, ← Finset.Icc_succ_left_eq_Ioc 0 ⌊x⌋₊] at hh
      norm_num only [Nat.cast_zero, zero_add, div_one] at hh
      change (∑ i ∈ Finset.Icc 1 ⌊x⌋₊, ((i : ℝ) ^ 2)⁻¹) ≤ 2 at hh
      linarith only [hh]

/-- A nonnegative increasing weight on a real interval has right-endpoint
sum through its floor within one terminal value of its integral. This allows
a common real endpoint even when the lcm does not divide the length. -/
private theorem abs_floor_sum_integral_le {f : ℝ → ℝ} (hf : Monotone f) (hf₀ : 0 ≤ f 0) {x : ℝ}
    (hx : 0 ≤ x) : |(∑ m ∈ Finset.Icc 1 ⌊x⌋₊, f m) - ∫ u in 0..x, f u| ≤ f x := by
  let N := ⌊x⌋₊
  have hN : (N : ℝ) ≤ x := Nat.floor_le hx
  have hN' : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlo := MonotoneOn.sum_le_integral (a := N) (x₀ := 0) (hf.monotoneOn _)
  have hhi := MonotoneOn.integral_le_sum (a := N) (x₀ := 0) (hf.monotoneOn _)
  simp only [zero_add] at hlo hhi
  let F (n : ℕ) := f (n : ℝ)
  have he : ∑ m ∈ Finset.Icc 1 N, F m = ∑ i ∈ Finset.range N, F (i + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sub F (show 1 ≤ N + 1 from Nat.succ_le_succ (Nat.zero_le N)),
      Finset.sum_range_succ', Finset.sum_range_one, add_sub_cancel_right]
  have htel := Finset.sum_range_succ' F N
  rw [Finset.sum_range_succ] at htel
  have htail :=
    intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hN hf.intervalIntegrable
      (intervalIntegrable_const (c := f x)) (fun t ht ↦ hf ht.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at htail
  have htail' :=
    htail.trans (mul_le_of_le_one_left (hf₀.trans (hf hx)) (by linarith only [hN'] : x - N ≤ 1))
  have htail₀ :=
    intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hN
      (fun u hu ↦ hf₀.trans (hf ((Nat.cast_nonneg N).trans hu.1)))
  have hadd :=
    intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hf.intervalIntegrable (a := 0) (b := (N : ℝ))) (hf.intervalIntegrable (b := x))
  change |(∑ m ∈ Finset.Icc 1 N, F m) - _| ≤ _
  rw [he, abs_le]
  change (∑ i ∈ Finset.range N, F i) ≤ _ at hlo
  change _ ≤ ∑ i ∈ Finset.range N, F (i + 1) at hhi
  have htel' : (∑ i ∈ Finset.range N, F i) + f N = (∑ i ∈ Finset.range N, F (i + 1)) + f 0 := by
    simpa only [F, Nat.cast_zero] using htel
  constructor <;> linarith only [hlo, hhi, htel', hadd, htail', htail₀, hf hN, hf₀]

/-- On a common real length axis, the complementary logarithm for divisor
`d` is zero up to `dV` and equals the logarithm of the ratio above it. -/
noncomputable def realComplementLog (V d : ℕ) (u : ℝ) : ℝ :=
  Real.log (max 1 (u / ((d : ℝ) * V)))

/-- At a multiple of the divisor the real and discrete complementary
logarithms agree, with no quotient rounding. -/
private theorem realComplementLog_nat {V d n : ℕ} (hV : 0 < V) (hd : 0 < d) (hn : d ∣ n) :
    realComplementLog V d n = complementLog V (n / d) := by
  have hp := Nat.cast_pos (α := ℝ).mpr hV
  have hd' := Nat.cast_pos (α := ℝ).mpr hd
  unfold realComplementLog complementLog
  rw [← div_div, ← Nat.cast_div hn hd'.ne']
  by_cases h : V < n / d
  · rw [ite_eq_left h, max_eq_right ((one_le_div hp).mpr (Nat.cast_le.mpr h.le))]
  · rw [ite_eq_right h, max_eq_left ((div_le_one hp).mpr (Nat.cast_le.mpr (le_of_not_gt h))),
      Real.log_one]

/-- For a positive divisor pair, replace the inner common-multiple sum by
the integral of the two real cutoff logarithms on the common interval from
zero to the length, divided by the lcm. The error is at most the terminal product. -/
theorem complement_pair_integral_error {V d e : ℕ} (hV : 0 < V) (hd : 0 < d) (he : 0 < e) (X : ℕ) :
    let l := Nat.lcm d e
    let w (u : ℝ) := realComplementLog V d u * realComplementLog V e u
    |(∑ m ∈ Finset.Icc 1 (X / l), complementLog V (l * m / d) * complementLog V (l * m / e)) -
          (l : ℝ)⁻¹ * ∫ u in 0..(X : ℝ), w u| ≤
      w X := by
  intro l w
  have hl := Nat.cast_pos (α := ℝ).mpr (Nat.lcm_pos hd he)
  have hp (a : ℕ) (u : ℝ) : 0 ≤ realComplementLog V a u := Real.log_nonneg (le_max_left _ _)
  have hm (a : ℕ) : Monotone (realComplementLog V a) := fun _ _ h ↦
    Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
      (max_le_max_left 1
        (div_le_div_of_nonneg_right h (mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg V))))
  have hw : Monotone w := fun _ _ h ↦ mul_le_mul (hm d h) (hm e h) (hp e _) (hp d _)
  have hb :=
    abs_floor_sum_integral_le (f := fun u ↦ w ((l : ℝ) * u))
      (fun _ _ h ↦ hw (mul_le_mul_of_nonneg_left h hl.le)) (mul_nonneg (hp d _) (hp e _))
      (div_nonneg (Nat.cast_nonneg X) hl.le)
  rw [Nat.floor_div_natCast, Nat.floor_natCast, intervalIntegral.integral_comp_mul_left w hl.ne',
    mul_zero, mul_div_cancel₀ _ hl.ne', smul_eq_mul] at hb
  have hf (m : ℕ) :
    w ((l : ℝ) * m) = complementLog V (l * m / d) * complementLog V (l * m / e) := by
    dsimp only [w]
    rw [← Nat.cast_mul,
      realComplementLog_nat hV hd ((Nat.dvd_lcm_left d e).trans (dvd_mul_right l m)),
      realComplementLog_nat hV he ((Nat.dvd_lcm_right d e).trans (dvd_mul_right l m))]
  simpa only [hf, mul_div_cancel₀ _ hl.ne'] using hb

/-- Partition a square of positive integer pairs by their gcd. After division
by the common gcd each fiber is the coprime part of a square with quotient cutoff. -/
theorem sum_pairs_by_gcd (D : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, f d e) =
      ∑ g ∈ Finset.Icc 1 D,
        ∑ a ∈ Finset.Icc 1 (D / g),
          ∑ b ∈ (Finset.Icc 1 (D / g)).filter (fun b ↦ a.Coprime b), f (g * a) (g * b) := by
  let S (n : ℕ) := Finset.Icc 1 n
  let T (g : ℕ) := ((S (D / g)) ×ˢ (S (D / g))).filter (fun p ↦ p.1.Coprime p.2)
  let pack (g : ℕ) (p : ℕ × ℕ) := (g * p.1, g * p.2)
  let unpack (p : ℕ × ℕ) : Σ _ : ℕ, ℕ × ℕ := ⟨p.1.gcd p.2, p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2⟩
  have hmem {g : ℕ} {a b : ℕ} (hg : g ∈ S D) (hab : (a, b) ∈ T g) : pack g (a, b) ∈ S D ×ˢ S D := by
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
    have hg₀ := (Finset.mem_Icc.mp hg).1
    have hm {j : ℕ} (hj : j ∈ S (D / g)) : g * j ∈ S D :=
      Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hg₀ (Finset.mem_Icc.mp hj).1,
          (Nat.mul_comm g j) ▸ (Nat.le_div_iff_mul_le hg₀).mp (Finset.mem_Icc.mp hj).2⟩
    exact Finset.mem_product.mpr ⟨hm ha, hm hb⟩
  have hinv {g : ℕ} {a b : ℕ} (hg : g ∈ S D) (hab : (a, b) ∈ T g) :
    unpack (pack g (a, b)) = ⟨g, a, b⟩ := by
    have hc : a.gcd b = 1 := (Finset.mem_filter.mp hab).2
    simp only [unpack, pack, Nat.gcd_mul_left, hc, mul_one,
      Nat.mul_div_cancel_left _ (Finset.mem_Icc.mp hg).1]
  have hsplit :
    (∑ p ∈ (S D).sigma T, f (pack p.1 p.2).1 (pack p.1 p.2).2) = ∑ p ∈ S D ×ˢ S D, f p.1 p.2 := by
    apply Finset.sum_bij (fun p _ ↦ pack p.1 p.2)
    · rintro ⟨g, a, b⟩ h
      exact hmem (Finset.mem_sigma.mp h).1 (Finset.mem_sigma.mp h).2
    · rintro ⟨g, a, b⟩ h ⟨j, c, d⟩ h' he
      exact
        (hinv (Finset.mem_sigma.mp h).1 (Finset.mem_sigma.mp h).2).symm.trans
          ((congrArg unpack he).trans (hinv (Finset.mem_sigma.mp h').1 (Finset.mem_sigma.mp h').2))
    · rintro ⟨a, b⟩ h
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp h
      let g := a.gcd b
      have hg := Nat.gcd_pos_of_pos_left b (Finset.mem_Icc.mp ha).1
      have hq {j : ℕ} (hj : j ∈ S D) (hd : g ∣ j) : j / g ∈ S (D / g) :=
        Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hj).1 hd) hg,
            Nat.div_le_div_right (Finset.mem_Icc.mp hj).2⟩
      have hga := Nat.gcd_dvd_left a b
      have hgb := Nat.gcd_dvd_right a b
      refine
        ⟨unpack (a, b),
          Finset.mem_sigma.mpr
            ⟨Finset.mem_Icc.mpr
                ⟨hg, (Nat.le_of_dvd (Finset.mem_Icc.mp ha).1 hga).trans (Finset.mem_Icc.mp ha).2⟩,
              Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hq ha hga, hq hb hgb⟩, Nat.coprime_div_gcd_div_gcd hg⟩⟩,
          ?_⟩
      simp only [unpack, pack, Nat.mul_div_cancel' hga, Nat.mul_div_cancel' hgb]
    · exact fun _ _ ↦ rfl
  rw [Finset.sum_product] at hsplit
  refine hsplit.symm.trans ?_
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro g _
  simp only [T, Finset.sum_filter, Finset.sum_product, pack, S]

/-- The signed reciprocal-lcm kernel obtained by putting every divisor
pair on the common real integration interval. -/
noncomputable def densityIntegralKernel (V d e : ℕ) (u : ℝ) : ℝ :=
  let l := Nat.lcm d e
  (ArithmeticFunction.moebius (l / d) : ℝ) * ArithmeticFunction.moebius (l / e) *
    squarefreeDensityFactor ((l / d) * (l / e)) *
    (l : ℝ)⁻¹ *
    (realComplementLog V d u * realComplementLog V e u)

/-- At a reduced coprime pair the signed reciprocal-lcm kernel factors
into the two density logarithmic weights at the common scale, divided by
the gcd. The upper bounds on the reduced indices activate both logarithms. -/
theorem density_kernel_gcd_pair {V g a b : ℕ} {u : ℝ} (hg : 0 < g) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (haU : (a : ℝ) ≤ u / ((g : ℝ) * V)) (hbU : (b : ℝ) ≤ u / ((g : ℝ) * V)) :
    densityIntegralKernel V (g * a) (g * b) u =
      (g : ℝ)⁻¹ *
        (densityLogWeight (u / ((g : ℝ) * V)) a * densityLogWeight (u / ((g : ℝ) * V)) b) := by
  dsimp only [densityIntegralKernel]
  have he (j : ℕ) (hj : 0 < j) (hu : (j : ℝ) ≤ u / ((g : ℝ) * V)) :
    realComplementLog V (g * j) u = Real.log ((u / ((g : ℝ) * V)) / j) := by
    have hh : u / (((g * j : ℕ) : ℝ) * V) = (u / ((g : ℝ) * V)) / j := by
      rw [Nat.cast_mul, div_div, mul_right_comm]
    rw [realComplementLog, hh, max_eq_right ((one_le_div (Nat.cast_pos.mpr hj)).mpr hu)]
  rw [Nat.lcm_mul_left, hc.lcm_eq_mul, Nat.mul_div_mul_left _ _ hg, Nat.mul_div_mul_left _ _ hg,
    Nat.mul_div_cancel_left _ ha, Nat.mul_div_cancel _ hb, squarefreeDensityFactor_mul hc.symm,
    he a ha haU, he b hb hbU]
  simp only [densityLogWeight, Nat.cast_mul, mul_inv_rev, one_div]
  ring

/-- On the active square of divisors at a given integration point, the
signed kernel is bounded by eight hundred times the harmonic sum of the
possible gcds. Each gcd fiber is a coprime logarithmic rectangle. -/
theorem density_integrand_abs_le (V : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    let D := ⌊u / V⌋₊
    |∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, densityIntegralKernel V d e u| ≤
      800 * ∑ g ∈ Finset.Icc 1 D, 1 / (g : ℝ) := by
  intro D
  rw [sum_pairs_by_gcd, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg ↦ ?_)
  let x := u / ((g : ℝ) * V)
  have hx : 0 ≤ x := div_nonneg hu (mul_nonneg (Nat.cast_nonneg g) (Nat.cast_nonneg V))
  have hcut : ⌊x⌋₊ = D / g := by
    dsimp only [x, D]
    rw [mul_comm (g : ℝ), ← div_div, Nat.floor_div_natCast]
  have hb := abs_coprime_density_rectangle_le x x
  rw [hcut] at hb
  have hactive {a : ℕ} (ha : a ∈ Finset.Icc 1 (D / g)) : (a : ℝ) ≤ x :=
    (Nat.le_floor_iff hx).mp (hcut ▸ (Finset.mem_Icc.mp ha).2)
  have he :
    (∑ a ∈ Finset.Icc 1 (D / g),
        ∑ b ∈ (Finset.Icc 1 (D / g)).filter (fun b ↦ a.Coprime b),
          densityIntegralKernel V (g * a) (g * b) u) =
      (g : ℝ)⁻¹ *
        ∑ a ∈ Finset.Icc 1 (D / g),
          densityLogWeight x a *
            ∑ b ∈ (Finset.Icc 1 (D / g)).filter (fun b ↦ a.Coprime b), densityLogWeight x b := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb'
    obtain ⟨hb', hc⟩ := Finset.mem_filter.mp hb'
    exact
      density_kernel_gcd_pair (Finset.mem_Icc.mp hg).1 (Finset.mem_Icc.mp ha).1
        (Finset.mem_Icc.mp hb').1 hc (hactive ha) (hactive hb')
  rw [he, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg g)), one_div, mul_comm (800 : ℝ)]
  exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (Nat.cast_nonneg g))

/-- The complementary logarithm vanishes outside the active divisor interval
at a nonnegative integration point. -/
private theorem realComplementLog_outside {V d : ℕ} {u : ℝ} (hV : 0 < V) (hu : 0 ≤ u)
    (hd : ⌊u / V⌋₊ < d) : realComplementLog V d u = 0 := by
  have hp := Nat.cast_pos (α := ℝ).mpr hV
  have hd₀ := Nat.cast_pos (α := ℝ).mpr (Nat.zero_le _ |>.trans_lt hd)
  have hh := lt_of_not_ge (fun h ↦ hd.not_ge ((Nat.le_floor_iff (div_nonneg hu hp.le)).mpr h))
  rw [realComplementLog,
    max_eq_left ((div_le_one (mul_pos hd₀ hp)).mpr ((div_lt_iff₀ hp).mp hh).le), Real.log_one]

/-- On the fixed divisor square through `X / V`, the integral of the signed
kernel is bounded by the length times eight hundred times the harmonic sum.
At each point remove the zero rows and columns above its active cutoff. -/
theorem density_kernel_integral_le {V : ℕ} (hV : 0 < V) (X : ℕ) :
    let S := Finset.Icc 1 (X / V)
    |∫ u in 0..(X : ℝ), ∑ d ∈ S, ∑ e ∈ S, densityIntegralKernel V d e u| ≤
      (800 * ∑ g ∈ S, 1 / (g : ℝ)) * X := by
  intro S
  have hb (u : ℝ) (hu : u ∈ Set.Ioc 0 (X : ℝ)) :
    |∑ d ∈ S, ∑ e ∈ S, densityIntegralKernel V d e u| ≤ 800 * ∑ g ∈ S, 1 / (g : ℝ) := by
    let A := Finset.Icc 1 ⌊u / V⌋₊
    have hle : ⌊u / V⌋₊ ≤ X / V := by
      simpa only [Nat.floor_div_natCast, Nat.floor_natCast] using
        Nat.floor_mono (div_le_div_of_nonneg_right hu.2 (Nat.cast_nonneg V))
    have hsub : A ⊆ S := Finset.Icc_subset_Icc_right hle
    have hz {j : ℕ} (hj : j ∈ S) (hna : j ∉ A) : realComplementLog V j u = 0 :=
      realComplementLog_outside hV hu.1.le
        (lt_of_not_ge fun h ↦ hna (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, h⟩))
    have he :
      (∑ d ∈ A, ∑ e ∈ A, densityIntegralKernel V d e u) =
        ∑ d ∈ S, ∑ e ∈ S, densityIntegralKernel V d e u := by
      apply Finset.sum_subset_zero_on_sdiff hsub
      · intro d hd
        obtain ⟨hd, hna⟩ := Finset.mem_sdiff.mp hd
        simp only [densityIntegralKernel, hz hd hna, zero_mul, mul_zero, Finset.sum_const_zero]
      · intro d _
        exact
          Finset.sum_subset hsub fun e he hna ↦ by
            simp only [densityIntegralKernel, hz he hna, mul_zero]
    rw [← he]
    exact
      (density_integrand_abs_le V hu.1.le).trans
        (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
            div_nonneg zero_le_one (Nat.cast_nonneg j))
          (by norm_num only))
  have hi :=
    intervalIntegral.norm_integral_le_of_norm_le_const (f := fun u ↦
      ∑ d ∈ S, ∑ e ∈ S, densityIntegralKernel V d e u) (a := 0) (b := (X : ℝ)) (C :=
      800 * ∑ g ∈ S, 1 / (g : ℝ))
      (fun u hu ↦ by
        rw [Set.uIoc_of_le (Nat.cast_nonneg X)] at hu
        exact (Real.norm_eq_abs _).trans_le (hb u hu))
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) X)] using hi

/-- Multiplying an error by the two Möbius signs and their local density factor
does not increase its absolute value. This controls the signed error for each lcm pair. -/
theorem abs_density_pair_mul_le (a b : ℕ) (x : ℝ) :
    |(ArithmeticFunction.moebius a : ℝ) * ArithmeticFunction.moebius b *
          squarefreeDensityFactor (a * b) *
          x| ≤
      |x| := by
  have hm (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  have hp (p : ℕ) : 0 ≤ (p : ℝ) / (p + 1) :=
    div_nonneg (Nat.cast_nonneg p) (add_nonneg (Nat.cast_nonneg p) zero_le_one)
  have hq (p : ℕ) : (p : ℝ) / (p + 1) ≤ 1 :=
    (div_le_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg p) zero_lt_one)).2
      (le_add_of_nonneg_right zero_le_one)
  have hf : |squarefreeDensityFactor (a * b)| ≤ 1 := by
    rw [squarefreeDensityFactor, abs_of_nonneg (Finset.prod_nonneg fun p _ ↦ hp p)]
    exact Finset.prod_le_one₀ (fun p _ ↦ hp p) (fun p _ ↦ hq p)
  simp only [abs_mul]
  exact
    mul_le_of_le_one_left (abs_nonneg x)
      ((mul_le_of_le_one_left (abs_nonneg _)
            ((mul_le_of_le_one_left (abs_nonneg _) (hm a)).trans (hm b))).trans
        hf)

/-- For positive cutoffs and divisor indices, the signed discrepancy between the
lcm progression and its integral is bounded by the terminal logarithmic weight. -/
theorem signed_pair_integral_error {V d e : ℕ} (hV : 0 < V) (hd : 0 < d) (he : 0 < e) (X : ℕ) :
    let l := Nat.lcm d e
    let c :=
      (ArithmeticFunction.moebius (l / d) : ℝ) * ArithmeticFunction.moebius (l / e) *
        squarefreeDensityFactor ((l / d) * (l / e))
    |c * (∑ m ∈ Finset.Icc 1 (X / l), complementLog V (l * m / d) * complementLog V (l * m / e)) -
          ∫ u in 0..(X : ℝ), densityIntegralKernel V d e u| ≤
      realComplementLog V d X * realComplementLog V e X := by
  intro l c
  simp only [densityIntegralKernel, intervalIntegral.integral_const_mul]
  change |c * _ - (c * (l : ℝ)⁻¹) * _| ≤ _
  rw [mul_assoc c (l : ℝ)⁻¹, ← mul_sub]
  exact (abs_density_pair_mul_le _ _ _).trans (complement_pair_integral_error hV hd he X)

/-- Summing the signed progression errors costs at most the square of the sum
of terminal logarithms. Continuity permits integrating the finite kernel sum termwise. -/
theorem cutoff_density_integral_error {V : ℕ} (hV : 0 < V) (X : ℕ) :
    let S := Finset.Icc 1 (X / V)
    |cutoffDensityForm V X squarefreeDensityFactor -
          ∫ u in 0..(X : ℝ), ∑ d ∈ S, ∑ e ∈ S, densityIntegralKernel V d e u| ≤
      (∑ d ∈ S, realComplementLog V d X) ^ 2 := by
  intro S
  have hc (d : ℕ) : Continuous (realComplementLog V d) :=
    (continuous_const.max (continuous_id.div_const _)).log
      (fun _ ↦ ne_of_gt (zero_lt_one.trans_le (le_max_left _ _)))
  have hi (d e : ℕ) :
    IntervalIntegrable (densityIntegralKernel V d e) MeasureTheory.volume 0 (X : ℝ) :=
    (continuous_const.mul ((hc d).mul (hc e))).intervalIntegrable ..
  have hr (d : ℕ) :
    IntervalIntegrable (fun u ↦ ∑ e ∈ S, densityIntegralKernel V d e u) MeasureTheory.volume 0
      (X : ℝ) := by
    convert IntervalIntegrable.sum S (fun e _ ↦ hi d e) using 1
    ext u
    exact (Finset.sum_apply _ _ _).symm
  rw [intervalIntegral.integral_finsetSum (s := S) (fun d _ ↦ hr d)]
  simp only [intervalIntegral.integral_finsetSum (fun e _ ↦ hi _ e)]
  have hs (f : ℕ → ℝ) : (∑ d ∈ S, f d) ^ 2 = ∑ d ∈ S, ∑ e ∈ S, f d * f e := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [hs]
  dsimp only [S, cutoffDensityForm]
  simp only [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he ↦ ?_)
  simpa only [mul_assoc] using
    signed_pair_integral_error hV (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he).1 X

/-- For positive cutoff `V`, the signed discrete density form is bounded by the
integrated harmonic estimate plus the total endpoint error. -/
theorem cutoff_density_form_le {V : ℕ} (hV : 0 < V) (X : ℕ) :
    let S := Finset.Icc 1 (X / V)
    |cutoffDensityForm V X squarefreeDensityFactor| ≤
      (800 * ∑ g ∈ S, 1 / (g : ℝ)) * X + (∑ d ∈ S, realComplementLog V d X) ^ 2 := by
  intro S
  let I := ∫ u in 0..(X : ℝ), ∑ d ∈ S, ∑ e ∈ S, densityIntegralKernel V d e u
  let A := cutoffDensityForm V X squarefreeDensityFactor
  calc
    |A| = |I + (A - I)| := by rw [add_comm, sub_add_cancel]
    _ ≤ |I| + |A - I| := abs_add_le _ _
    _ ≤ _ := add_le_add (density_kernel_integral_le hV X) (cutoff_density_integral_error hV X)

/-- The absolute value of the coprime reciprocal-square Möbius series is at most
two for every modulus, by comparison of finite sums with the inverse-square sum. -/
theorem abs_coprimeSquareSeries_le (k : ℕ) : |coprimeSquareSeries k| ≤ 2 := by
  apply le_of_tendsto (tendsto_coprimeSquareMobiusSum k).abs
  filter_upwards with Y
  unfold coprimeSquareMobiusSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hm (j : ℕ) : |(ArithmeticFunction.moebius j : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := j)
  calc
    _ ≤ ∑ j ∈ (Finset.Icc 1 Y).filter (fun j ↦ k.Coprime j), ((j : ℝ) ^ 2)⁻¹ := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_div, abs_of_nonneg (sq_nonneg (j : ℝ)), ← one_div]
      exact div_le_div_of_nonneg_right (hm j) (sq_nonneg _)
    _ ≤ ∑ j ∈ Finset.Icc 1 Y, ((j : ℝ) ^ 2)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ ↦ inv_nonneg.mpr (sq_nonneg _))
    _ ≤ 2 := by
      have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (Y + 1)
      rw [Finset.Ioo_add_one_right_eq_Ioc, ← Finset.Icc_succ_left_eq_Ioc 0 Y] at h
      norm_num only [Nat.cast_zero, zero_add, div_one] at h
      exact h

/-- A constant multiplying every density coefficient scales the entire finite form. -/
theorem cutoffDensityForm_mul_const (V X : ℕ) (C : ℕ → ℝ) (b : ℝ) :
    cutoffDensityForm V X (fun q ↦ C q * b) = cutoffDensityForm V X C * b := by
  unfold cutoffDensityForm
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- The complementary-divisor remainder has an explicit mean-square bound for
every positive cutoff at most the length. The harmonic main term and endpoint
error come from integrating the signed density, and the square root bounds the
squarefree-count discrepancy. -/
theorem cutoff_remainder_density_le {V X : ℕ} (hV : 0 < V) (hVX : V ≤ X) :
    let D := X / V
    let S := Finset.Icc 1 D
    let H := ∑ j ∈ S, 1 / (j : ℝ)
    (∑ n ∈ Finset.Icc 1 X,
        ((∑ d ∈ n.divisors, logMobiusWeight V d) -
            (ArithmeticFunction.vonMangoldt n + (if n = 1 then Real.log V else 0))) ^
          2) ≤
      ((800 * H) * X + (∑ d ∈ S, realComplementLog V d X) ^ 2) * 2 +
        Real.sqrt (100 * Real.log ((X : ℝ) / V) ^ 4 * (D : ℝ) ^ 2 * X * H ^ 9) := by
  intro D S H
  have he := (le_abs_self _).trans (cutoff_density_limit_discrepancy hV hVX)
  rw [cutoffDensityForm_mul_const] at he
  have hm :=
    mul_le_mul (cutoff_density_form_le hV X) (abs_coprimeSquareSeries_le 1) (abs_nonneg _)
      ((abs_nonneg _).trans (cutoff_density_form_le hV X))
  rw [← abs_mul] at hm
  linarith only [he, (le_abs_self _).trans hm]

/-- For a positive cutoff at most the length, the sum of the terminal logarithms
is at most the real quotient. The factorial bound controls the integer part,
and the tangent bound for the logarithm absorbs the fractional part. -/
theorem sum_terminal_log_le {V X : ℕ} (hV : 0 < V) (hVX : V ≤ X) :
    (∑ d ∈ Finset.Icc 1 (X / V), realComplementLog V d X) ≤ (X : ℝ) / V := by
  let D := X / V
  let t := (X : ℝ) / V
  have hD : 0 < D := Nat.div_pos hVX hV
  have hDr := Nat.cast_pos (α := ℝ).mpr hD
  have ht : (D : ℝ) ≤ t := Nat.cast_div_le
  have ht₀ := hDr.trans_le ht
  have he (d : ℕ) (hd : d ∈ Finset.Icc 1 D) :
    realComplementLog V d X = Real.log t - Real.log d := by
    have hd₀ := Nat.cast_pos (α := ℝ).mpr (Finset.mem_Icc.mp hd).1
    have hdt := (Nat.cast_le (α := ℝ)).mpr (Finset.mem_Icc.mp hd).2
    rw [realComplementLog, mul_comm (d : ℝ), ← div_div,
      max_eq_right ((one_le_div hd₀).mpr (hdt.trans ht)), Real.log_div ht₀.ne' hd₀.ne']
  change (∑ d ∈ Finset.Icc 1 D, _) ≤ t
  rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
    Nat.add_sub_cancel, show Finset.Icc 1 D = Finset.Ioc 0 D from rfl,
    Real.sum_log_eq_log_factorial]
  have hh := Real.log_le_sub_one_of_pos (div_pos ht₀ hDr)
  rw [Real.log_div ht₀.ne' hDr.ne'] at hh
  have hb := mul_le_mul_of_nonneg_right hh hDr.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hDr.ne', one_mul] at hb
  nlinarith only [hb, log_factorial_ge hD]

/-- Uniformly above a fixed power greater than one half, the complementary
remainder moment grows at most linearly in the length times its harmonic factor. -/
theorem eventually_cutoff_remainder_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop,
      ∀ V : ℕ,
        0 < V →
          V ≤ X →
          (X : ℝ) ^ (1 / 2 + ε) ≤ V →
          (∑ n ∈ Finset.Icc 1 X,
              ((∑ d ∈ n.divisors, logMobiusWeight V d) -
                  (ArithmeticFunction.vonMangoldt n + (if n = 1 then Real.log V else 0))) ^
                2) ≤
            (1600 * (∑ j ∈ Finset.Icc 1 (X / V), 1 / (j : ℝ)) + 3) * X := by
  filter_upwards [eventually_cutoff_square_budget hε] with X hx
  intro V hV hVX hv
  have hxp := Nat.one_le_cast (α := ℝ).mpr (hV.trans_le hVX)
  have hp := Nat.cast_pos (α := ℝ).mpr hV
  have hs : Real.sqrt X ≤ V := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hxp (le_add_of_nonneg_right hε.le)).trans hv
  have hq : (X : ℝ) / V ≤ Real.sqrt X := by
    apply (div_le_iff₀ hp).mpr
    calc
      (X : ℝ) = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt (Nat.cast_nonneg X)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
  have hpos :=
    Finset.sum_nonneg (s := Finset.Icc 1 (X / V))
      (fun d _ ↦ Real.log_nonneg (le_max_left 1 ((X : ℝ) / ((d : ℝ) * V))))
  have ht := pow_le_pow_left₀ hpos ((sum_terminal_log_le hV hVX).trans hq) 2
  rw [Real.sq_sqrt (Nat.cast_nonneg X)] at ht
  have hb := mul_le_mul_of_nonneg_right (hx V hV hVX hv) (Nat.cast_nonneg X)
  rw [mul_right_comm _ _ (X : ℝ), ← pow_two] at hb
  have he := (Real.sqrt_le_iff).mpr ⟨Nat.cast_nonneg X, hb⟩
  have hm := cutoff_remainder_density_le hV hVX
  dsimp only at hm
  change (∑ d ∈ Finset.Icc 1 (X / V), realComplementLog V d X) ^ 2 ≤ X at ht
  linarith only [hm, ht, he]

/-- For every fixed exponent above one half, sufficiently large lengths admit
a uniform Graham mean-square estimate with only one harmonic factor in the
complementary contribution, for all ordered positive cutoffs in the stated range. -/
theorem eventually_graham_mean_square_switch {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop,
      ∀ U V : ℕ,
        0 < U →
          U ≤ V →
          V ≤ X →
          (X : ℝ) ^ (1 / 2 + ε) ≤ V →
          (∑ n ∈ Finset.Ioc 0 X, (∑ d ∈ n.divisors, grahamWeight U V d) ^ 2) ≤
            4 *
                ((Real.log X) ^ 2 + (Real.log 4 + 4) * (X : ℝ) * Real.log X +
                  100 * (X : ℝ) * (9 + 8 * Real.log U / Real.log 2) +
                  (U : ℝ) ^ 2) +
              2 * ((1600 * (∑ j ∈ Finset.Icc 1 (X / V), 1 / (j : ℝ)) + 3) * X) := by
  filter_upwards [eventually_cutoff_remainder_le hε] with X hx
  intro U V hU hUV hVX hv
  exact graham_mean_square_of_remainder hU hUV hVX (hx V (hU.trans_le hUV) hVX hv)

/-- Above the square-root power threshold the unnormalised Graham mean square
is bounded by an absolute constant times `X (1 + log X)`, plus the lower-cutoff
rounding term. The estimate is uniform in both ordered cutoffs. -/
theorem eventually_graham_log_length_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop,
      ∀ U V : ℕ,
        0 < U →
          U ≤ V →
          V ≤ X →
          (X : ℝ) ^ (1 / 2 + ε) ≤ V →
          (∑ n ∈ Finset.Ioc 0 X, (∑ d ∈ n.divisors, grahamWeight U V d) ^ 2) ≤
            (7000 + 4 * Real.log 4 + 3200 / Real.log 2) * (X * (1 + Real.log X)) +
              4 * (U : ℝ) ^ 2 := by
  filter_upwards [eventually_graham_mean_square_switch hε] with X hx
  intro U V hU hUV hVX hv
  have hV := hU.trans_le hUV
  have hX := hV.trans_le hVX
  have h₀ := Nat.cast_nonneg (α := ℝ) X
  have hl := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hX)
  have hu := Real.log_le_log (Nat.cast_pos.mpr hU) (Nat.cast_le.mpr (hUV.trans hVX))
  have hh := harmonic_le_one_add_log (X / V)
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  simp only [← one_div] at hh
  have hd :=
    Real.log_le_log (Nat.cast_pos (α := ℝ).mpr (Nat.div_pos hVX hV))
      (Nat.cast_le.mpr (Nat.div_le_self X V))
  have hH := mul_le_mul_of_nonneg_right (hh.trans (add_le_add_right hd 1)) h₀
  have hs := mul_le_mul_of_nonneg_right (Real.log_le_self h₀) hl
  have h₂ := Real.log_pos (by norm_num only : (1 : ℝ) < 2)
  have h₄ := Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 4)
  have hU' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu h₂.le) h₀
  have hm := hx U V hU hUV hVX hv
  simp only [div_eq_mul_inv] at hU' hm hH ⊢
  nlinarith only [hm, hH, hs, hU', h₀, mul_nonneg h₀ hl, mul_nonneg h₀ h₄,
    mul_nonneg h₀ (inv_nonneg.mpr h₂.le)]

/-- If the logarithmic width controls the log length and absorbs the lower
cutoff error, the normalised switched mean square is uniformly of order
`X / log (V/U)` above the square-root power threshold. -/
theorem eventually_graham_normalized_switch {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      ∀ U V : ℕ,
        0 < U →
          U ≤ V →
            V ≤ X →
              (X : ℝ) ^ (1 / 2 + ε) ≤ V →
                let L := Real.log ((V : ℝ) / U)
                0 < L →
                  1 + Real.log X ≤ K * L →
                  (U : ℝ) ^ 2 ≤ X * L →
                  (∑ n ∈ Finset.Ioc 0 X, ((∑ d ∈ n.divisors, grahamWeight U V d) / L) ^ 2) ≤
                    ((7000 + 4 * Real.log 4 + 3200 / Real.log 2) * K + 4) * (X / L) := by
  filter_upwards [eventually_graham_log_length_le hε] with X hx
  intro U V hU hUV hVX hv L hL hsep hfloor
  let C := 7000 + 4 * Real.log 4 + 3200 / Real.log 2
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact
      add_nonneg
        (add_nonneg (by norm_num only)
          (mul_nonneg (by norm_num only) (Real.log_nonneg (by norm_num only))))
        (div_nonneg (by norm_num only) (Real.log_nonneg (by norm_num only)))
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsep (Nat.cast_nonneg X)) hC
  have hm := hx U V hU hUV hVX hv
  change _ ≤ C * _ + _ at hm
  have hbound :
    (∑ n ∈ Finset.Ioc 0 X, (∑ d ∈ n.divisors, grahamWeight U V d) ^ 2) ≤ (C * K + 4) * (X * L) := by
    nlinarith only [hm, hb, hfloor]
  simp only [div_pow, ← Finset.sum_div]
  refine (div_le_div_of_nonneg_right hbound (sq_nonneg L)).trans_eq ?_
  change (C * K + 4) * (X * L) / L ^ 2 = (C * K + 4) * (X / L)
  rw [mul_div_assoc, pow_two, ← div_div, mul_div_cancel_right₀ _ hL.ne']

end PseudoPrime.AnalyticNumberTheory.Arithmetic
