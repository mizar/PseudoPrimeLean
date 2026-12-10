/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianPairCharacterData
import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticTripleCharacters
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterTriangleZeroMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lower interpolation envelope for a signed spline prime sum -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A trace in the interval `[-1/3, 1]` times a real spline value is bounded
below by the worst of its endpoint multiples. -/
theorem spline_knot_envelope_le {T F : ℝ} (hlo : -1 / 3 ≤ T) (hhi : T ≤ 1) :
    min F (-F / 3) ≤ T * F := by
  rcases le_total 0 F with hF | hF
  · exact
      (min_le_right _ _).trans
        (by
          have h := mul_le_mul_of_nonneg_right hlo hF
          linarith only [h])
  · exact (min_le_left _ _).trans (by simpa only [one_mul] using mul_le_mul_of_nonpos_right hhi hF)

/-- Interpolating the worst endpoint multiples gives a lower bound on the
trace times the interpolated spline value throughout a grid cell. This is
the signed envelope needed for arguments below the cutoff. -/
theorem spline_cell_envelope_le {T A B t : ℝ} (hlo : -1 / 3 ≤ T) (hhi : T ≤ 1) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) : (1 - t) * min A (-A / 3) + t * min B (-B / 3) ≤ T * ((1 - t) * A + t * B) := by
  calc
    _ ≤ (1 - t) * (T * A) + t * (T * B) :=
      add_le_add (mul_le_mul_of_nonneg_left (spline_knot_envelope_le hlo hhi) (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left (spline_knot_envelope_le hlo hhi) ht₀)
    _ = _ := by rw [mul_add, mul_left_comm T (1 - t), mul_left_comm T t]

/-- In a finite prime-power sum, points at or below the cutoff keep their
original spline values. Above the cutoff, the signed cell envelope gives a
lower bound after multiplication by any nonnegative prime-power weight. -/
theorem spline_prime_sum_lower (M : Finset ℕ) (X : ℝ) (F H : ℝ → ℝ) (T W : ℕ → ℝ)
    (hW : ∀ m ∈ M, 0 ≤ W m) (hT : ∀ m ∈ M, -1 / 3 ≤ T m ∧ T m ≤ 1)
    (hpass :
      ∀ m ∈ M, (m : ℝ) ≤ X → T m = 1 ∧ H (Real.log X - Real.log m) = F (Real.log X - Real.log m))
    (hcell :
      ∀ m ∈ M,
        X < (m : ℝ) →
          ∃ A B t : ℝ,
            0 ≤ t ∧
              t ≤ 1 ∧
              F (Real.log X - Real.log m) = (1 - t) * A + t * B ∧
              H (Real.log X - Real.log m) ≤ (1 - t) * min A (-A / 3) + t * min B (-B / 3)) :
    (∑ m ∈ M, W m * H (Real.log X - Real.log m)) ≤
      ∑ m ∈ M, W m * (T m * F (Real.log X - Real.log m)) := by
  apply Finset.sum_le_sum
  intro m hm
  apply mul_le_mul_of_nonneg_left _ (hW m hm)
  rcases le_or_gt (m : ℝ) X with hle | hgt
  · obtain ⟨ht, hF⟩ := hpass m hm hle
    rw [ht, one_mul, hF]
  · obtain ⟨A, B, t, ht₀, ht₁, hF, hH⟩ := hcell m hm hgt
    rw [hF]
    exact hH.trans (spline_cell_envelope_le (hT m hm).1 (hT m hm).2 ht₀ ht₁)

/-- The mean of the three pair characters at their original levels. This
trace retains the character values at nonunits of the full triple modulus. -/
noncomputable def splinePairTrace {p q r : ℕ} (hp : Odd p) (hq : Odd q) (hr : Odd r) (m : ℕ) : ℝ :=
  ((NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq) m).re +
      (NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr) m).re +
      (NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr) m).re) /
    3

/-- Every integer has pair trace in `[-1/3, 1]`, by the simultaneous lower
bound and the individual character norm bounds. -/
theorem spline_pair_trace_bounds {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] (hp : Odd p)
    (hq : Odd q) (hr : Odd r) (m : ℕ) :
    -1 / 3 ≤ splinePairTrace hp hq hr m ∧ splinePairTrace hp hq hr m ≤ 1 := by
  let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
  let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
  let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
  have ha := (Complex.re_le_norm (a m)).trans (a.norm_le_one _)
  have hb := (Complex.re_le_norm (b m)).trans (b.norm_le_one _)
  have hc := (Complex.re_le_norm (c m)).trans (c.norm_le_one _)
  have h := pair_character_sum_ge_neg_one (m : ℤ) p q r (hp.mul hq) (hp.mul hr) (hq.mul hr)
  simp only [Int.cast_natCast] at h
  change -1 / 3 ≤ ((a m).re + (b m).re + (c m).re) / 3 ∧ ((a m).re + (b m).re + (c m).re) / 3 ≤ 1
  exact ⟨by linarith only [h], by linarith only [ha, hb, hc]⟩

/-- If every tested prime passes, each pair character equals one on every
positive integer through the cutoff, so the mean of the three also equals one. -/
theorem spline_pair_trace_one {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) {X : ℝ}
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    {m : ℕ} (hm : 0 < m) (hmX : (m : ℝ) ≤ X) : splinePairTrace hp hq hr m = 1 := by
  have hX : 0 ≤ X := (Nat.cast_nonneg m).trans hmX
  have hB := (Nat.le_floor_iff hX).mpr hmX
  have h := (pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass).2.2.2.2.2.2
  have hnat (l : ℕ) (hle : l ≤ ⌊X⌋₊) : (l : ℝ) ≤ X := (Nat.le_floor_iff hX).mp hle
  have ha := character_one_on_initial_interval (fun l hl hle ↦ (h l hl (hnat l hle)).1) m hm hB
  have hb := character_one_on_initial_interval (fun l hl hle ↦ (h l hl (hnat l hle)).2.1) m hm hB
  have hc := character_one_on_initial_interval (fun l hl hle ↦ (h l hl (hnat l hle)).2.2) m hm hB
  rw [splinePairTrace, ha, hb, hc, Complex.one_re]
  norm_num only

/-- The prime-power sum for a passing uniform triple dominates the unsigned
envelope sum. The von Mangoldt weight divided by the square root is
nonnegative, and the three pair characters supply the required trace bounds. -/
theorem spline_ukt_prime_sum_lower {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) (X : ℝ) (M : Finset ℕ) (F H : ℝ → ℝ)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hM : ∀ m ∈ M, 0 < m) (heq : ∀ u : ℝ, 0 ≤ u → H u = F u) (hX : 0 < X)
    (hcell :
      ∀ u : ℝ,
        u < 0 →
          ∃ A B t : ℝ,
            0 ≤ t ∧
              t ≤ 1 ∧
              F u = (1 - t) * A + t * B ∧ H u ≤ (1 - t) * min A (-A / 3) + t * min B (-B / 3)) :
    (∑ m ∈ M, (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * H (Real.log X - Real.log m)) ≤
      ∑ m ∈ M,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          (splinePairTrace hp hq hr m * F (Real.log X - Real.log m)) := by
  apply spline_prime_sum_lower M X F H (splinePairTrace hp hq hr)
  · exact fun m _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg m)
  · exact fun m _ ↦ spline_pair_trace_bounds hp hq hr m
  · exact fun m hm hle ↦
      ⟨spline_pair_trace_one hn ho hu hprod hp hq hr hpass (hM m hm) hle,
        heq _ (sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr (hM m hm)) hle))⟩
  · exact fun m _ hlt ↦ hcell _ (sub_neg.mpr (Real.log_lt_log hX hlt))

/-- For a passing uniform triple, a pointwise clipped envelope bounds
the signed prime-power sum below. This applies to cubic and refined
cells because the hypothesis compares the envelope to the actual value. -/
theorem spline_ukt_sum_ge_clipped {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 0 < X) (M : Finset ℕ) (F H : ℝ → ℝ)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hM : ∀ m ∈ M, 0 < m) (heq : ∀ u : ℝ, 0 ≤ u → H u = F u)
    (hclip : ∀ u : ℝ, u < 0 → H u ≤ min (F u) (-F u / 3)) :
    (∑ m ∈ M, (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * H (Real.log X - Real.log m)) ≤
      ∑ m ∈ M,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          (splinePairTrace hp hq hr m * F (Real.log X - Real.log m)) := by
  apply Finset.sum_le_sum
  intro m hm
  apply
    mul_le_mul_of_nonneg_left _
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg m))
  rcases le_or_gt (m : ℝ) X with hle | hgt
  · rw [spline_pair_trace_one hn ho hu hprod hp hq hr hpass (hM m hm) hle, one_mul,
      heq _ (sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr (hM m hm)) hle))]
  · exact
      (hclip _ (sub_neg.mpr (Real.log_lt_log hX hgt))).trans
        (spline_knot_envelope_le (spline_pair_trace_bounds hp hq hr m).1
          (spline_pair_trace_bounds hp hq hr m).2)

/-- The cubic Bernstein evaluator, with controls ordered from left to right. -/
noncomputable def cubicBernstein (a b c d x : ℝ) : ℝ :=
  (1 - x) ^ 3 * a + 3 * x * (1 - x) ^ 2 * b + 3 * x ^ 2 * (1 - x) * c + x ^ 3 * d

/-- The blossom of a cubic: the symmetric, separately affine extension
of its Bernstein evaluator to three arguments. -/
noncomputable def cubicBlossom (a b c d x y z : ℝ) : ℝ :=
  (1 - x) * (1 - y) * (1 - z) * a +
    (x * (1 - y) * (1 - z) + (1 - x) * y * (1 - z) + (1 - x) * (1 - y) * z) * b +
    (x * y * (1 - z) + x * (1 - y) * z + (1 - x) * y * z) * c +
    x * y * z * d

/-- Restricting a cubic to the segment from `x` to `y` gives four controls
obtained by evaluating the blossom at triples of the segment endpoints. -/
theorem cubic_bernstein_restrict (a b c d x y t : ℝ) :
    cubicBernstein a b c d ((1 - t) * x + t * y) =
      cubicBernstein (cubicBlossom a b c d x x x) (cubicBlossom a b c d x x y)
        (cubicBlossom a b c d x y y) (cubicBlossom a b c d y y y) t := by
  unfold cubicBernstein cubicBlossom
  ring

/-- The negative-side control transformation takes the smaller of the
two linear bounds required by the three-character test. -/
noncomputable def splineLowerControl (a : ℝ) : ℝ :=
  min a (-a / 3)

/-- A positive linear combination of clipped controls lies below the
clipped linear combination. This applies to both cubic evaluation and
restriction to a subinterval. -/
private theorem spline_lower_controls {a b c d p q r s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : 0 ≤ s) :
    p * splineLowerControl a + q * splineLowerControl b + r * splineLowerControl c +
        s * splineLowerControl d ≤
      splineLowerControl (p * a + q * b + r * c + s * d) := by
  apply le_min
  · exact
      add_le_add
        (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hp)
            (mul_le_mul_of_nonneg_left (min_le_left _ _) hq))
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hr))
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hs)
  · have ha := mul_le_mul_of_nonneg_left (min_le_right a (-a / 3)) hp
    have hb := mul_le_mul_of_nonneg_left (min_le_right b (-b / 3)) hq
    have hc := mul_le_mul_of_nonneg_left (min_le_right c (-c / 3)) hr
    have hd := mul_le_mul_of_nonneg_left (min_le_right d (-d / 3)) hs
    change _ ≤ -_ / 3
    dsimp only [splineLowerControl]
    linarith only [ha, hb, hc, hd]

/-- Bernstein clipping bounds the cubic by both required linear bounds
on the entire cell. -/
theorem cubic_bernstein_lower (a b c d t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cubicBernstein (splineLowerControl a) (splineLowerControl b) (splineLowerControl c)
        (splineLowerControl d) t ≤
      splineLowerControl (cubicBernstein a b c d t) :=
  spline_lower_controls (pow_nonneg (sub_nonneg.mpr ht.2) _)
    (mul_nonneg (mul_nonneg (by norm_num only) ht.1) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num only) (sq_nonneg _)) (sub_nonneg.mpr ht.2))
    (pow_nonneg ht.1 _)

/-- Clipping after blossom evaluation improves on evaluating the
blossom with clipped controls, for arguments in the unit interval. -/
private theorem cubic_blossom_lower (a b c d x y z : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    cubicBlossom (splineLowerControl a) (splineLowerControl b) (splineLowerControl c)
        (splineLowerControl d) x y z ≤
      splineLowerControl (cubicBlossom a b c d x y z) := by
  have X := sub_nonneg.mpr hx.2
  have Y := sub_nonneg.mpr hy.2
  have Z := sub_nonneg.mpr hz.2
  exact
    spline_lower_controls (mul_nonneg (mul_nonneg X Y) Z)
      (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hx.1 Y) Z) (mul_nonneg (mul_nonneg X hy.1) Z))
        (mul_nonneg (mul_nonneg X Y) hz.1))
      (add_nonneg
        (add_nonneg (mul_nonneg (mul_nonneg hx.1 hy.1) Z) (mul_nonneg (mul_nonneg hx.1 Y) hz.1))
        (mul_nonneg (mul_nonneg X hy.1) hz.1))
      (mul_nonneg (mul_nonneg hx.1 hy.1) hz.1)

/-- On a refined cell, clipping its four new Bernstein controls gives
a lower envelope at least as large as clipping on the original cell,
and it still satisfies both required upper bounds. -/
theorem cubic_bernstein_refined_lower (a b c d x y t : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let F := cubicBernstein a b c d ((1 - t) * x + t * y)
    let H :=
      cubicBernstein (splineLowerControl a) (splineLowerControl b) (splineLowerControl c)
        (splineLowerControl d) ((1 - t) * x + t * y)
    let K :=
      cubicBernstein (splineLowerControl (cubicBlossom a b c d x x x))
        (splineLowerControl (cubicBlossom a b c d x x y))
        (splineLowerControl (cubicBlossom a b c d x y y))
        (splineLowerControl (cubicBlossom a b c d y y y)) t
    H ≤ K ∧ K ≤ splineLowerControl F := by
  dsimp only
  constructor
  · rw [cubic_bernstein_restrict]
    unfold cubicBernstein
    exact
      add_le_add
        (add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_left (cubic_blossom_lower a b c d x x x hx hx hx)
              (pow_nonneg (sub_nonneg.mpr ht.2) _))
            (mul_le_mul_of_nonneg_left (cubic_blossom_lower a b c d x x y hx hx hy)
              (mul_nonneg (mul_nonneg (by norm_num only) ht.1) (sq_nonneg _))))
          (mul_le_mul_of_nonneg_left (cubic_blossom_lower a b c d x y y hx hy hy)
            (mul_nonneg (mul_nonneg (by norm_num only) (sq_nonneg _)) (sub_nonneg.mpr ht.2))))
        (mul_le_mul_of_nonneg_left (cubic_blossom_lower a b c d y y y hy hy hy) (pow_nonneg ht.1 _))
  · rw [cubic_bernstein_restrict]
    exact cubic_bernstein_lower _ _ _ _ t ht

/-- The refined negative-side cubic is a pointwise lower bound for the
signed spline value for every admissible three-character trace. -/
theorem cubic_bernstein_refined_trace (a b c d x y t T : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hlo : -1 / 3 ≤ T) (hhi : T ≤ 1) :
    cubicBernstein (splineLowerControl (cubicBlossom a b c d x x x))
        (splineLowerControl (cubicBlossom a b c d x x y))
        (splineLowerControl (cubicBlossom a b c d x y y))
        (splineLowerControl (cubicBlossom a b c d y y y)) t ≤
      T * cubicBernstein a b c d ((1 - t) * x + t * y) := by
  exact
    (cubic_bernstein_refined_lower a b c d x y t hx hy ht).2.trans (spline_knot_envelope_le hlo hhi)

/-- All four cubic Bernstein basis functions have integral one quarter
on the unit interval. -/
theorem integral_cubic_bernstein (a b c d : ℝ) :
    (∫ t in (0 : ℝ)..1, cubicBernstein a b c d t) = (a + b + c + d) / 4 := by
  let F (t : ℝ) :=
    a * t + (3 * b - 3 * a) * t ^ 2 / 2 + (3 * a - 6 * b + 3 * c) * t ^ 3 / 3 +
      (d - a + 3 * b - 3 * c) * t ^ 4 / 4
  have hd (t : ℝ) : HasDerivAt F (cubicBernstein a b c d t) t := by
    have h :=
      (((hasDerivAt_id t).const_mul a).add
            ((((hasDerivAt_id t).pow 2).const_mul (3 * b - 3 * a)).div_const 2)).add
        ((((hasDerivAt_id t).pow 3).const_mul (3 * a - 6 * b + 3 * c)).div_const 3)
    have h' := h.add ((((hasDerivAt_id t).pow 4).const_mul (d - a + 3 * b - 3 * c)).div_const 4)
    change HasDerivAt F _ t at h'
    convert h' using 1
    simp only [cubicBernstein, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hc : Continuous (cubicBernstein a b c d) := by
    unfold cubicBernstein
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hc.intervalIntegrable _ _)]
  dsimp only [F]
  ring

/-- A nonnegative Bernstein coefficient increment gives a weighted
integral gain of at least the sum of the increments times one quarter
of any nonnegative lower bound for the weight on the cell. -/
theorem cubic_bernstein_integral_gain (a b c d A B C D : ℝ) (w : ℝ → ℝ) (hw : Continuous w) {m : ℝ}
    (hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, m ≤ w t) (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (hd : d ≤ D) :
    m * ((A - a) + (B - b) + (C - c) + (D - d)) / 4 ≤
      ∫ t in (0 : ℝ)..1, w t * (cubicBernstein A B C D t - cubicBernstein a b c d t) := by
  let p := cubicBernstein (A - a) (B - b) (C - c) (D - d)
  have he (t : ℝ) : p t = cubicBernstein A B C D t - cubicBernstein a b c d t := by
    unfold p cubicBernstein
    ring
  have hp : Continuous p := by
    unfold p cubicBernstein
    fun_prop
  have hpos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ p t := by
    have h₀ := sub_nonneg.mpr ht.2
    unfold p cubicBernstein
    exact
      add_nonneg
        (add_nonneg
          (add_nonneg (mul_nonneg (pow_nonneg h₀ _) (sub_nonneg.mpr ha))
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) ht.1) (sq_nonneg _))
              (sub_nonneg.mpr hb)))
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) (sq_nonneg _)) h₀)
            (sub_nonneg.mpr hc)))
        (mul_nonneg (pow_nonneg ht.1 _) (sub_nonneg.mpr hd))
  have hi :=
    intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      ((continuous_const.mul hp).intervalIntegrable 0 1) ((hw.mul hp).intervalIntegrable 0 1)
      (fun t ht ↦ mul_le_mul_of_nonneg_right (hm t ht) (hpos t ht))
  change (∫ t in (0 : ℝ)..1, m * p t) ≤ ∫ t in (0 : ℝ)..1, w t * p t at hi
  rw [intervalIntegral.integral_const_mul] at hi
  change m * (∫ t in (0 : ℝ)..1, cubicBernstein (A - a) (B - b) (C - c) (D - d) t) ≤ _ at hi
  rw [integral_cubic_bernstein, ← mul_div_assoc] at hi
  simpa only [he] using hi

/-- On a refined cell, each control increment contributes its quarter
share times a lower bound for the cell weight. The integration variable
is normalized to the unit interval. -/
theorem cubic_bernstein_refined_gain (a b c d x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (w : ℝ → ℝ) (hw : Continuous w) {m : ℝ}
    (hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, m ≤ w t) :
    let old (p q r : ℝ) :=
      cubicBlossom (splineLowerControl a) (splineLowerControl b) (splineLowerControl c)
        (splineLowerControl d) p q r
    let new (p q r : ℝ) := splineLowerControl (cubicBlossom a b c d p q r)
    let Δ (p q r : ℝ) := new p q r - old p q r
    m * (Δ x x x + Δ x x y + Δ x y y + Δ y y y) / 4 ≤
      ∫ t in (0 : ℝ)..1,
        w t *
          (cubicBernstein (new x x x) (new x x y) (new x y y) (new y y y) t -
            cubicBernstein (splineLowerControl a) (splineLowerControl b) (splineLowerControl c)
              (splineLowerControl d) ((1 - t) * x + t * y)) := by
  intro old new Δ
  simp_rw [cubic_bernstein_restrict (splineLowerControl a) (splineLowerControl b)
      (splineLowerControl c) (splineLowerControl d) x y]
  exact
    cubic_bernstein_integral_gain _ _ _ _ _ _ _ _ w hw hm
      (cubic_blossom_lower a b c d x x x hx hx hx) (cubic_blossom_lower a b c d x x y hx hx hy)
      (cubic_blossom_lower a b c d x y y hx hy hy) (cubic_blossom_lower a b c d y y y hy hy hy)

/-- Clip a rational control using the bounds imposed by the three-character trace. -/
private def ratLowerControl (a : ℚ) : ℚ :=
  min a (-a / 3)

/-- The rational clipping operation computes the corresponding real control. -/
private theorem rat_lower_control_cast (a : ℚ) :
    (ratLowerControl a : ℝ) = splineLowerControl (a : ℝ) := by
  simp only [ratLowerControl, splineLowerControl, Rat.cast_min, Rat.cast_div, Rat.cast_neg,
    Rat.cast_ofNat]

/-- Evaluate the real cubic blossom using exact rational arithmetic. -/
def ratCubicBlossom (a b c d x y z : ℚ) : ℚ :=
  (1 - x) * (1 - y) * (1 - z) * a +
    (x * (1 - y) * (1 - z) + (1 - x) * y * (1 - z) + (1 - x) * (1 - y) * z) * b +
    (x * y * (1 - z) + x * (1 - y) * z + (1 - x) * y * z) * c +
    x * y * z * d

/-- Casting the rational blossom gives the real blossom. -/
private theorem rat_cubic_blossom_cast (a b c d x y z : ℚ) :
    (ratCubicBlossom a b c d x y z : ℝ) = cubicBlossom a b c d x y z := by
  simp only [ratCubicBlossom, cubicBlossom, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_one]

/-- The sum of the four changes in clipping controls after restriction
to the subcell with endpoints `x` and `y`. All arithmetic is rational. -/
def cubicRefinementGain (a b c d x y : ℚ) : ℚ :=
  let delta (p q r : ℚ) :=
    ratLowerControl (ratCubicBlossom a b c d p q r) -
      ratCubicBlossom (ratLowerControl a) (ratLowerControl b) (ratLowerControl c)
        (ratLowerControl d) p q r
  delta x x x + delta x x y + delta x y y + delta y y y

/-- The numerator of the cubic blossom at `x/128, y/128, z/128`,
with common denominator `128^3`. -/
private def intDyadicBlossom (a b c d x y z : ℤ) : ℤ :=
  (128 - x) * (128 - y) * (128 - z) * a +
    (x * (128 - y) * (128 - z) + (128 - x) * y * (128 - z) + (128 - x) * (128 - y) * z) * b +
    (x * y * (128 - z) + x * (128 - y) * z + (128 - x) * y * z) * c +
    x * y * z * d

/-- The scaled lower clip `3 * min(v, -v/3)` on integer numerators. -/
private def intClipNumerator (v : ℤ) : ℤ :=
  min (3 * v) (-v)

/-- Integer numerator of the refinement gain on dyadic subcell `i`.
All terms use the common denominator `3 * 128^3`. -/
def cubicRefinementNumerator (a b c d i : ℤ) : ℤ :=
  let delta (p q r : ℤ) :=
    intClipNumerator (intDyadicBlossom a b c d p q r) -
      intDyadicBlossom (intClipNumerator a) (intClipNumerator b) (intClipNumerator c)
        (intClipNumerator d) p q r
  delta i i i + delta i i (i + 1) + delta i (i + 1) (i + 1) + delta (i + 1) (i + 1) (i + 1)

/-- Casting the integer blossom numerator and dividing by the grid
denominator recovers the rational blossom. -/
private theorem int_dyadic_blossom_eq (a b c d x y z : ℤ) :
    (intDyadicBlossom a b c d x y z : ℚ) / 128 ^ 3 =
      ratCubicBlossom a b c d ((x : ℚ) / 128) ((y : ℚ) / 128) ((z : ℚ) / 128) := by
  simp only [intDyadicBlossom, ratCubicBlossom, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat]
  ring

/-- After dividing by a positive scale, integer clipping gives the
rational lower control with an additional denominator of three. -/
private theorem int_clip_numerator_eq (v : ℤ) {q : ℚ} (hq : 0 < q) :
    (intClipNumerator v : ℚ) / (3 * q) = ratLowerControl ((v : ℚ) / q) := by
  rw [intClipNumerator, Int.cast_min, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, ←
    min_div_div_right (mul_nonneg (by norm_num only) hq.le), ratLowerControl]
  congr 1 <;> ring

/-- A dyadic subcell's rational gain is obtained from its integer
numerator by a single division. -/
theorem cubic_refinement_numerator_eq (a b c d i : ℤ) :
    (cubicRefinementNumerator a b c d i : ℚ) / (3 * 128 ^ 3) =
      cubicRefinementGain a b c d ((i : ℚ) / 128) (((i : ℚ) + 1) / 128) := by
  have h (x y z : ℤ) :
    ((intClipNumerator (intDyadicBlossom a b c d x y z) -
              intDyadicBlossom (intClipNumerator a) (intClipNumerator b) (intClipNumerator c)
                (intClipNumerator d) x y z :
            ℤ) :
          ℚ) /
        (3 * 128 ^ 3) =
      ratLowerControl (ratCubicBlossom a b c d ((x : ℚ) / 128) ((y : ℚ) / 128) ((z : ℚ) / 128)) -
        ratCubicBlossom (ratLowerControl a) (ratLowerControl b) (ratLowerControl c)
          (ratLowerControl d) ((x : ℚ) / 128) ((y : ℚ) / 128) ((z : ℚ) / 128) := by
    rw [Int.cast_sub, sub_div, int_clip_numerator_eq _ (by norm_num only : (0 : ℚ) < 128 ^ 3),
      int_dyadic_blossom_eq]
    have hc (v : ℤ) : ratLowerControl (v : ℚ) = (intClipNumerator v : ℚ) / 3 := by
      simpa only [mul_one, div_one] using (int_clip_numerator_eq v (q := 1) zero_lt_one).symm
    simp only [hc, ratCubicBlossom, intDyadicBlossom, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat]
    ring
  simp only [cubicRefinementNumerator, cubicRefinementGain, Int.cast_add, add_div, h, Int.cast_one]

/-- The sum of the four Bernstein controls after restriction to an interval. -/
private def rationalControlSum (a b c d x y : ℚ) : ℚ :=
  ratCubicBlossom a b c d x x x + ratCubicBlossom a b c d x x y + ratCubicBlossom a b c d x y y +
    ratCubicBlossom a b c d y y y

/-- The width times the control sum is additive across a shared endpoint.
The polynomial identity holds for any endpoints and any rational controls. -/
private theorem rational_control_sum_split (a b c d x m y : ℚ) :
    (y - x) * rationalControlSum a b c d x y =
      (m - x) * rationalControlSum a b c d x m + (y - m) * rationalControlSum a b c d m y := by
  unfold rationalControlSum ratCubicBlossom
  ring

/-- Clipping on four restricted controls agrees with multiplication by one
common slope. A nonnegative row has slope minus one third and a
nonpositive row has slope one. -/
def CubicLinearClip (a b c d x y slope : ℚ) : Prop :=
  (∀ p ∈ ({x, y} : Finset ℚ),
    ∀ q ∈ ({x, y} : Finset ℚ),
      ∀ r ∈ ({x, y} : Finset ℚ),
        ratLowerControl (ratCubicBlossom a b c d p q r) = slope * ratCubicBlossom a b c d p q r)

/-- For restrictions with linear clipping, the control gain is the difference
of two control sums, one scaled by the common slope. -/
private theorem cubic_gain_eq_linear {a b c d x y slope : ℚ}
    (h : CubicLinearClip a b c d x y slope) :
    cubicRefinementGain a b c d x y =
      slope * rationalControlSum a b c d x y -
        rationalControlSum (ratLowerControl a) (ratLowerControl b) (ratLowerControl c)
          (ratLowerControl d) x y := by
  have hx : x ∈ ({x, y} : Finset ℚ) := Finset.mem_insert_self _ _
  have hy : y ∈ ({x, y} : Finset ℚ) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  unfold cubicRefinementGain rationalControlSum
  simp only [h x hx x hx x hx, h x hx x hx y hy, h x hx y hy y hy, h y hy y hy y hy]
  ring

/-- On intervals that clip with the same slope, the total width-weighted
refinement gain does not depend on the location of the subdivision. -/
theorem cubic_gain_weighted_split {a b c d x m y slope : ℚ}
    (hxy : CubicLinearClip a b c d x y slope) (hxm : CubicLinearClip a b c d x m slope)
    (hmy : CubicLinearClip a b c d m y slope) :
    (y - x) * cubicRefinementGain a b c d x y =
      (m - x) * cubicRefinementGain a b c d x m + (y - m) * cubicRefinementGain a b c d m y := by
  rw [cubic_gain_eq_linear hxy, cubic_gain_eq_linear hxm, cubic_gain_eq_linear hmy]
  have h₁ := rational_control_sum_split a b c d x m y
  have h₂ :=
    rational_control_sum_split (ratLowerControl a) (ratLowerControl b) (ratLowerControl c)
      (ratLowerControl d) x m y
  linear_combination slope * h₁ - h₂

/-- Affine restriction transforms the blossom by replacing its controls,
with the new control arguments expressed on the unit interval. -/
private theorem rat_blossom_restrict (a b c d x y p q r : ℚ) :
    ratCubicBlossom a b c d ((1 - p) * x + p * y) ((1 - q) * x + q * y) ((1 - r) * x + r * y) =
      ratCubicBlossom (ratCubicBlossom a b c d x x x) (ratCubicBlossom a b c d x x y)
        (ratCubicBlossom a b c d x y y) (ratCubicBlossom a b c d y y y) p q r := by
  unfold ratCubicBlossom
  ring

/-- The blossom is a nonnegative combination of the controls on the unit cube. -/
private theorem rat_blossom_nonneg {a b c d p q r : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hp : p ∈ Set.Icc (0 : ℚ) 1) (hq : q ∈ Set.Icc (0 : ℚ) 1)
    (hr : r ∈ Set.Icc (0 : ℚ) 1) : 0 ≤ ratCubicBlossom a b c d p q r := by
  have hp' := sub_nonneg.mpr hp.2
  have hq' := sub_nonneg.mpr hq.2
  have hr' := sub_nonneg.mpr hr.2
  unfold ratCubicBlossom
  exact
    add_nonneg
      (add_nonneg
        (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp' hq') hr') ha)
          (mul_nonneg
            (add_nonneg
              (add_nonneg (mul_nonneg (mul_nonneg hp.1 hq') hr')
                (mul_nonneg (mul_nonneg hp' hq.1) hr'))
              (mul_nonneg (mul_nonneg hp' hq') hr.1))
            hb))
        (mul_nonneg
          (add_nonneg
            (add_nonneg (mul_nonneg (mul_nonneg hp.1 hq.1) hr')
              (mul_nonneg (mul_nonneg hp.1 hq') hr.1))
            (mul_nonneg (mul_nonneg hp' hq.1) hr.1))
          hc))
      (mul_nonneg (mul_nonneg (mul_nonneg hp.1 hq.1) hr.1) hd)

/-- Taking the normalized coordinate in a nondegenerate interval identifies
its points with points in the unit interval. -/
private theorem rat_normalized_coord {x y p : ℚ} (hxy : x < y) (hp : p ∈ Set.Icc x y) :
    let t := (p - x) / (y - x)
    t ∈ Set.Icc (0 : ℚ) 1 ∧ (1 - t) * x + t * y = p := by
  let t := (p - x) / (y - x)
  have h := sub_pos.mpr hxy
  refine ⟨⟨div_nonneg (sub_nonneg.mpr hp.1) h.le, (div_le_one h).mpr (sub_le_sub_right hp.2 _)⟩, ?_⟩
  calc
    (1 - t) * x + t * y = x + t * (y - x) := by ring
    _ = p := by
      dsimp only [t]
      rw [div_mul_cancel₀ _ h.ne', add_comm x, sub_add_cancel]

/-- A common sign of the four coarse controls also bounds every blossom
value taken anywhere inside the coarse interval. -/
private theorem rat_restricted_blossom_sign {a b c d x y sign p q r : ℚ} (hxy : x < y)
    (ha : 0 ≤ sign * ratCubicBlossom a b c d x x x) (hb : 0 ≤ sign * ratCubicBlossom a b c d x x y)
    (hc : 0 ≤ sign * ratCubicBlossom a b c d x y y) (hd : 0 ≤ sign * ratCubicBlossom a b c d y y y)
    (hp : p ∈ Set.Icc x y) (hq : q ∈ Set.Icc x y) (hr : r ∈ Set.Icc x y) :
    0 ≤ sign * ratCubicBlossom a b c d p q r := by
  obtain ⟨hp₀, hp₁⟩ := rat_normalized_coord hxy hp
  obtain ⟨hq₀, hq₁⟩ := rat_normalized_coord hxy hq
  obtain ⟨hr₀, hr₁⟩ := rat_normalized_coord hxy hr
  rw [← hp₁, ← hq₁, ← hr₁, rat_blossom_restrict]
  have he (A B C D P Q R : ℚ) :
    sign * ratCubicBlossom A B C D P Q R =
      ratCubicBlossom (sign * A) (sign * B) (sign * C) (sign * D) P Q R := by
    unfold ratCubicBlossom
    ring
  rw [he]
  exact rat_blossom_nonneg ha hb hc hd hp₀ hq₀ hr₀

/-- A nonnegative coarse control row gives slope minus one third on each
subinterval. A nonpositive row gives slope one. Compare only the four coarse
controls; the sign is preserved by each restricted blossom evaluation. -/
theorem cubic_linear_clip_of_coarse {a b c d x y u v sign slope : ℚ} (hxy : x < y)
    (hu : u ∈ Set.Icc x y) (hv : v ∈ Set.Icc x y) (ha : 0 ≤ sign * ratCubicBlossom a b c d x x x)
    (hb : 0 ≤ sign * ratCubicBlossom a b c d x x y) (hc : 0 ≤ sign * ratCubicBlossom a b c d x y y)
    (hd : 0 ≤ sign * ratCubicBlossom a b c d y y y)
    (hsgn : (sign = 1 ∧ slope = -(1 / 3)) ∨ (sign = -1 ∧ slope = 1)) :
    CubicLinearClip a b c d u v slope := by
  intro p hp q hq r hr
  have hmem (t : ℚ) (ht : t ∈ ({u, v} : Finset ℚ)) : t ∈ Set.Icc x y :=
    (Finset.mem_insert.mp ht).elim (fun e ↦ e.symm ▸ hu)
      (fun h ↦ (Finset.mem_singleton.mp h).symm ▸ hv)
  let z := ratCubicBlossom a b c d p q r
  have hz : 0 ≤ sign * z :=
    rat_restricted_blossom_sign hxy ha hb hc hd (hmem p hp) (hmem q hq) (hmem r hr)
  change ratLowerControl z = slope * z
  rcases hsgn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [one_mul] at hz
    rw [ratLowerControl, min_eq_right (by linarith only [hz])]
    ring
  · rw [neg_one_mul] at hz
    rw [ratLowerControl, one_mul, min_eq_left (by linarith only [hz])]

/-- Sum width-weighted gains along a finite subdivision whenever each
prefix and each elementary interval clips with one shared slope. -/
private theorem cubic_gain_subdivision {a b c d slope : ℚ} (x : ℕ → ℚ) (n : ℕ)
    (hp : ∀ i ≤ n, CubicLinearClip a b c d (x 0) (x i) slope)
    (hc : ∀ i < n, CubicLinearClip a b c d (x i) (x (i + 1)) slope) :
    (x n - x 0) * cubicRefinementGain a b c d (x 0) (x n) =
      ∑ i ∈ Finset.range n, (x (i + 1) - x i) * cubicRefinementGain a b c d (x i) (x (i + 1)) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_self, zero_mul]
  | succ n
    ih =>
    rw [Finset.sum_range_succ, ←
      ih (fun i hi ↦ hp i (hi.trans (Nat.le_succ n)))
        (fun i hi ↦ hc i (hi.trans (Nat.lt_succ_self n)))]
    exact cubic_gain_weighted_split (hp _ le_rfl) (hp _ (Nat.le_succ n)) (hc _ (Nat.lt_succ_self n))

/-- A row of adjacent dyadic subcells can be replaced by its single outer
gain times the row length when the four controls of the outer row have one
sign. The endpoints use the normalization of the 128-way refinement. -/
theorem cubic_gain_dyadic_block {a b c d sign slope : ℚ} (first len : ℕ) (hlen : 0 < len)
    (ha :
      0 ≤
        sign * ratCubicBlossom a b c d ((first : ℚ) / 128) ((first : ℚ) / 128) ((first : ℚ) / 128))
    (hb :
      0 ≤
        sign *
          ratCubicBlossom a b c d ((first : ℚ) / 128) ((first : ℚ) / 128)
            (((first + len : ℕ) : ℚ) / 128))
    (hc :
      0 ≤
        sign *
          ratCubicBlossom a b c d ((first : ℚ) / 128) (((first + len : ℕ) : ℚ) / 128)
            (((first + len : ℕ) : ℚ) / 128))
    (hd :
      0 ≤
        sign *
          ratCubicBlossom a b c d (((first + len : ℕ) : ℚ) / 128) (((first + len : ℕ) : ℚ) / 128)
            (((first + len : ℕ) : ℚ) / 128))
    (hsgn : (sign = 1 ∧ slope = -(1 / 3)) ∨ (sign = -1 ∧ slope = 1)) :
    let x (i : ℕ) := ((first + i : ℕ) : ℚ) / 128
    (∑ i ∈ Finset.range len, cubicRefinementGain a b c d (x i) (x (i + 1))) =
      (len : ℚ) * cubicRefinementGain a b c d (x 0) (x len) := by
  let x (i : ℕ) := ((first + i : ℕ) : ℚ) / 128
  have hmono : Monotone x := fun i j hij ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_left hij first)) (by decide)
  have hx : x 0 < x len :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.add_lt_add_left hlen first)) (by decide)
  have hm (i : ℕ) (hi : i ≤ len) : x i ∈ Set.Icc (x 0) (x len) := ⟨hmono (Nat.zero_le i), hmono hi⟩
  have hclip (i j : ℕ) (hi : i ≤ len) (hj : j ≤ len) : CubicLinearClip a b c d (x i) (x j) slope :=
    cubic_linear_clip_of_coarse hx (hm i hi) (hm j hj) ha hb hc hd hsgn
  have h :=
    cubic_gain_subdivision x len (fun i hi ↦ hclip 0 i (Nat.zero_le len) hi)
      (fun i hi ↦ hclip i (i + 1) hi.le (Nat.succ_le_of_lt hi))
  have hstep (i : ℕ) : x (i + 1) - x i = 1 / 128 := by
    simp only [x, Nat.cast_add, Nat.cast_one]
    ring
  have hlen' : x len - x 0 = (len : ℚ) / 128 := by
    simp only [x, Nat.cast_add]
    ring
  simp only [hstep, hlen', ← Finset.mul_sum] at h
  change (∑ i ∈ Finset.range len, cubicRefinementGain a b c d (x i) (x (i + 1))) = _
  linear_combination -128 * h

/-- Clipping after restriction cannot decrease any control compared with
restricting the already clipped controls. -/
private theorem rat_blossom_gain_nonneg (a b c d p q r : ℚ) (hp : (p : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1) (hr : (r : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤
      ratLowerControl (ratCubicBlossom a b c d p q r) -
        ratCubicBlossom (ratLowerControl a) (ratLowerControl b) (ratLowerControl c)
          (ratLowerControl d) p q r := by
  apply (Rat.cast_nonneg (K := ℝ)).mp
  simp only [Rat.cast_sub, rat_lower_control_cast, rat_cubic_blossom_cast]
  exact sub_nonneg.mpr (cubic_blossom_lower a b c d p q r hp hq hr)

/-- Every exact control gain on a subcell of the unit interval is
nonnegative. This permits dropping unchecked cells in a lower certificate. -/
theorem cubic_refinement_gain_nonneg (a b c d x y : ℚ) (hx : (x : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (hy : (y : ℝ) ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ cubicRefinementGain a b c d x y := by
  unfold cubicRefinementGain
  exact
    add_nonneg
      (add_nonneg
        (add_nonneg (rat_blossom_gain_nonneg a b c d x x x hx hx hx)
          (rat_blossom_gain_nonneg a b c d x x y hx hx hy))
        (rat_blossom_gain_nonneg a b c d x y y hx hy hy))
      (rat_blossom_gain_nonneg a b c d y y y hy hy hy)

/-- The exact rational gain computes the control sum in the weighted
integral estimate on a normalized subcell. -/
theorem cubic_refinement_rat_integral (a b c d x y : ℚ) (hx : (x : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (hy : (y : ℝ) ∈ Set.Icc (0 : ℝ) 1) (w : ℝ → ℝ) (hw : Continuous w) {m : ℝ}
    (hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, m ≤ w t) :
    let H (t : ℝ) :=
      cubicBernstein (splineLowerControl a) (splineLowerControl b) (splineLowerControl c)
        (splineLowerControl d) ((1 - t) * (x : ℝ) + t * (y : ℝ))
    let K (t : ℝ) :=
      cubicBernstein (splineLowerControl (cubicBlossom a b c d x x x))
        (splineLowerControl (cubicBlossom a b c d x x y))
        (splineLowerControl (cubicBlossom a b c d x y y))
        (splineLowerControl (cubicBlossom a b c d y y y)) t
    m * (cubicRefinementGain a b c d x y : ℝ) / 4 ≤ ∫ t in (0 : ℝ)..1, w t * (K t - H t) := by
  simpa only [cubicRefinementGain, Rat.cast_add, Rat.cast_sub, rat_lower_control_cast,
    rat_cubic_blossom_cast] using cubic_bernstein_refined_gain a b c d x y hx hy w hw hm

/-- The first `n` terms of the exponential series at a rational point.
At nonnegative inputs this gives a rational lower bound for the weight. -/
def splineExpTaylor (v : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, v ^ i / (i.factorial : ℚ)

/-- Nonnegativity of the remaining terms gives a lower bound for the
real exponential without any approximation to a transcendental value. -/
theorem spline_exp_taylor_le {v : ℚ} (hv : 0 ≤ v) (n : ℕ) :
    (splineExpTaylor v n : ℝ) ≤ Real.exp v := by
  simpa only [splineExpTaylor, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast] using
    (Real.sum_le_exp_of_nonneg ((Rat.cast_nonneg (K := ℝ)).mpr hv) n)

/-- On a unit subcell, the rational exponential series at its lower
exponent bounds the weight everywhere, so it can multiply the
rational control gain in the integral estimate. -/
theorem cubic_refinement_exp_integral (a b c d x y u v : ℚ) (n : ℕ)
    (hx : (x : ℝ) ∈ Set.Icc (0 : ℝ) 1) (hy : (y : ℝ) ∈ Set.Icc (0 : ℝ) 1) (hv : 0 ≤ v)
    (hvu : v ≤ u) :
    let H (t : ℝ) :=
      cubicBernstein (splineLowerControl a) (splineLowerControl b) (splineLowerControl c)
        (splineLowerControl d) ((1 - t) * (x : ℝ) + t * (y : ℝ))
    let K (t : ℝ) :=
      cubicBernstein (splineLowerControl (cubicBlossom a b c d x x x))
        (splineLowerControl (cubicBlossom a b c d x x y))
        (splineLowerControl (cubicBlossom a b c d x y y))
        (splineLowerControl (cubicBlossom a b c d y y y)) t
    ((splineExpTaylor v n * cubicRefinementGain a b c d x y / 4 : ℚ) : ℝ) ≤
      ∫ t in (0 : ℝ)..1, Real.exp ((1 - t) * (u : ℝ) + t * (v : ℝ)) * (K t - H t) := by
  have hw : Continuous (fun t : ℝ ↦ Real.exp ((1 - t) * (u : ℝ) + t * (v : ℝ))) := by fun_prop
  have hm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (splineExpTaylor v n : ℝ) ≤ Real.exp ((1 - t) * (u : ℝ) + t * (v : ℝ)) := by
    have he := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ((Rat.cast_le (K := ℝ)).mpr hvu))
    exact (spline_exp_taylor_le hv n).trans (Real.exp_le_exp.mpr (by nlinarith only [he]))
  simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat] using
    cubic_refinement_rat_integral a b c d x y hx hy _ hw hm

/-- A negative grid cell ends at `-13/2 + (j+1)/10240`.
The Taylor sum at that endpoint bounds the exponential weight at every
point of the cell, including all dyadic subcells. -/
theorem refined_cell_exp_weight {j : ℕ} (hj : j < 66560) {t : ℝ} (ht : t ≤ 1) :
    (splineExpTaylor (13 / 4 - ((j : ℚ) + 1) / 20480) 31 : ℝ) ≤
      Real.exp (-((-13 / 2 : ℝ) + ((j : ℝ) + t) / 10240) / 2) := by
  have hj' : (j : ℚ) + 1 ≤ 66560 := by exact_mod_cast Nat.succ_le_of_lt hj
  have hv : (0 : ℚ) ≤ 13 / 4 - ((j : ℚ) + 1) / 20480 := by linarith only [hj']
  refine (spline_exp_taylor_le hv 31).trans (Real.exp_le_exp.mpr ?_)
  simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_one]
  linarith only [ht]

end PseudoPrime.PrimeTestBounds.MillerRabin
