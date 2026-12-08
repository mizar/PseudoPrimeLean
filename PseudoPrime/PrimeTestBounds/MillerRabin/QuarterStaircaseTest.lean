/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.StaircaseCorrelation
public import PseudoPrime.PrimeTestBounds.MillerRabin.PrimePrefixMargin
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineGammaSpatial
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSamples
import PseudoPrime.Analysis.LogTaylorBounds

/-! # The single staircase test for the quarter-square extension -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The control heights of the `(350,20)` staircase from the finite
quarter-bound comparison. The last knot is at index 349. -/
private def quarterControl : Array ℤ :=
  #[226, 2265, 4080, 5496, 6381, 6650, 6277, 5364, 4502, 3787, 3194, 2706, 2306, 1980, 1718, 1512,
    1356, 1244, 1172, 1138, 1135]

/-- The knot abscissae are spaced by 18 except for the final knot at 349. -/
private def quarterNode (j : ℕ) : ℚ :=
  (min (18 * j) 349 : ℕ)

/-- The Lagrange basis weight for knot `j` in the four knots starting at
`k`, evaluated at the cell index `i` before rounding. -/
private def quarterBasis (i k j : ℕ) : ℚ :=
  ∏ l ∈ (Finset.Ico k (k + 4)).erase j, ((i : ℚ) - quarterNode l) / (quarterNode j - quarterNode l)

/-- Round the four-knot interpolant of the source control heights. Ties
follow the even-integer rule used for the other staircase interpolants. -/
private def quarterProto (i : ℕ) : ℤ :=
  let k := min ((i + 17) / 18 - 2) 17
  roundEven (∑ j ∈ Finset.Ico k (k + 4), (quarterControl[j]?.getD 0 : ℚ) * quarterBasis i k j)

/-- Each block of 50 source cells has nonnegative rounded heights. -/
private theorem quarter_proto_checked (b : Fin 7) :
    (List.range 50).all (fun i ↦ decide (0 ≤ quarterProto (50 * b.val + i))) = true := by
  revert b
  decide +kernel

/-- Recover the nonnegative rounded height at an index from its checked block. -/
private theorem quarter_proto_nonneg {i : ℕ} (hi : i < 350) : 0 ≤ quarterProto i := by
  have h := quarter_proto_checked ⟨i / 50, (Nat.div_lt_iff_lt_mul (by decide : 0 < 50)).mpr hi⟩
  have hp := List.all_eq_true.mp h (i % 50) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  exact of_decide_eq_true (by simpa only [Nat.div_add_mod] using hp)

/-- Reflect the 350 interpolated heights to make 700 cells. The common
factor 20 in the source cancels from the normalized autocorrelation. -/
private def quarterHeight (i : ℕ) : ℤ :=
  quarterProto (if i < 350 then i else 699 - i)

/-- Reflection preserves nonnegative heights on the two halves. -/
private theorem quarter_height_nonneg (i : ℕ) : 0 ≤ quarterHeight i := by
  unfold quarterHeight
  split
  · exact quarter_proto_nonneg (by assumption)
  · rename_i hi
    exact quarter_proto_nonneg ((Nat.sub_le_sub_left (le_of_not_gt hi) 699).trans_lt (by decide))

/-- The first height has the value of the first control knot. -/
private theorem quarter_height_zero : quarterHeight 0 = 226 := by decide +kernel

/-- The first height alone makes the denominator of the test positive. -/
private theorem quarter_square_mass_pos :
    0 < ∑ i ∈ Finset.range 700, (quarterHeight i : ℝ) ^ 2 := by
  have h :=
    Finset.single_le_sum (f := fun i ↦ (quarterHeight i : ℝ) ^ 2)
      (fun i (_ : i ∈ Finset.range 700) ↦ sq_nonneg _) (Finset.mem_range.mpr (by decide : 0 < 700))
  rw [quarter_height_zero] at h
  exact (by norm_num only : (0 : ℝ) < (226 : ℤ) ^ 2).trans_le h

/-- The real normalized autocorrelation of the finite quarter staircase
with cell width `1/50` and logarithmic support of radius 14. -/
noncomputable def quarterStairTest : ℝ → ℝ :=
  gridCorrelation 700 (1 / 50) (fun i ↦ (quarterHeight i : ℝ))

/-- Exact normalized value at the nonnegative logarithmic knot `k/50`.
The coefficient is computed from the integer heights at lag `k`. -/
def quarterStairKnot (k : ℕ) : ℚ :=
  ((∑ i ∈ Finset.range (700 - k), quarterHeight i * quarterHeight (i + k) : ℤ) : ℚ) /
    ((∑ i ∈ Finset.range 700, quarterHeight i ^ 2 : ℤ) : ℚ)

/-- On each of the 700 nonnegative cells, the test is the affine
interpolation of its two rational knot values. -/
theorem quarter_stair_test_cell {k : ℕ} (hk : k < 700) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    quarterStairTest (((k : ℝ) + t) / 50) =
      (1 - t) * (quarterStairKnot k : ℝ) + t * (quarterStairKnot (k + 1) : ℝ) := by
  rw [show ((k : ℝ) + t) / 50 = (1 / 50) * ((k : ℝ) + t) by ring, quarterStairTest,
    grid_correlation_interpolate (by norm_num only) hk h₀ h₁, quarterStairKnot, quarterStairKnot]
  simp only [Rat.cast_div, Rat.cast_intCast]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, add_div, mul_div_assoc]

/-- The prime-power weights vanish for all integers at or above this
cutoff, since their logarithms lie beyond the staircase support. -/
theorem quarter_stair_test_tail {m : ℕ} (hm : 1202610 ≤ m) : quarterStairTest (Real.log m) = 0 := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 1202610 20 12 14 (14001 / 1000) = true by
          decide +kernel)).1
  norm_num only [Rat.cast_ofNat] at h
  have hlog := h.trans (Real.log_le_log (by norm_num only) (Nat.cast_le.mpr hm))
  exact
    grid_correlation_zero (by norm_num only) _
      (by
        norm_num only; exact hlog.trans (le_abs_self _))

/-- All the analytic regularity and Fourier sign conditions for the
compact-test comparison hold for the fixed quarter staircase. -/
theorem quarter_stair_test_regular :
    Function.Even quarterStairTest ∧
      Continuous quarterStairTest ∧
      HasCompactSupport quarterStairTest ∧
      quarterStairTest 0 = 1 ∧
      (∀ x, 0 ≤ quarterStairTest x) ∧
      (∀ x, 14 < |x| → quarterStairTest x = 0) ∧
      (∀ t, 0 ≤ (splineAngularFourier quarterStairTest t).re) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ t, ‖splineAngularFourier quarterStairTest t‖ ≤ K / (1 / 4 + t ^ 2)) := by
  unfold quarterStairTest
  have hw : (0 : ℝ) < 1 / 50 := by norm_num only
  refine
    ⟨grid_correlation_even _ _ _, grid_correlation_continuous _ _ _, grid_correlation_compact hw _,
      grid_correlation_origin _ quarter_square_mass_pos,
      grid_correlation_nonneg _ (fun i _ ↦ Int.cast_nonneg (quarter_height_nonneg i)), fun x hx ↦
      grid_correlation_zero hw _
        (by
          norm_num only; exact hx.le),
      ?_, grid_correlation_fourier_decay hw quarter_square_mass_pos⟩
  intro t
  rw [grid_correlation_fourier hw, Complex.ofReal_re]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num only) quarter_square_mass_pos.le)

/-- The spatial gamma integrand is nonnegative on the positive half-line.
The normalized autocorrelation is at most one by the square-mass bound. -/
theorem quarter_stair_gamma_integrand_nonneg {y : ℝ} (hy : 0 < y) :
    0 ≤ refinedZetaGammaKernel y * (1 - quarterStairTest y) :=
  mul_nonneg (refined_zeta_gamma_kernel_nonneg hy)
    (sub_nonneg.mpr (grid_correlation_le_one (by norm_num only) quarter_square_mass_pos y))

/-- The archimedean correction for the fixed test is its spatial
integral against the even Dirichlet gamma kernel. This is the
normalization used by the finite comparison. -/
theorem quarter_stair_gamma_spatial :
    compactEvenGamma quarterStairTest =
      (Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi +
        2 * (∫ y in Set.Ioi (0 : ℝ), refinedZetaGammaKernel y * (1 - quarterStairTest y)) := by
  obtain ⟨he, hc, hs, h0, _, _, _, K, hK, hF⟩ := quarter_stair_test_regular
  simpa only [compactEvenGamma, h0, mul_one] using
    (spline_gamma_pair_re_spatial he hc
      (Complex.ofRealCLM.integrable_comp (hc.integrable_of_hasCompactSupport hs)) hK hF)

/-- The weight of a prime power in the finite comparison, including its
von Mangoldt coefficient and the real test value at its logarithm. -/
noncomputable def quarterStairWeight (m : ℕ) : ℝ :=
  2 * (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * quarterStairTest (Real.log m)

/-- For UKT inputs with logarithm in `[663,679.082]`, the scalar
mass and prefix comparisons for the fixed staircase imply the strict
quarter-square bound under GRH. The cutoff is grouped by base prime. -/
theorem quarter_stair_ukt_witness {n : ℕ} (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hlower : 663 ≤ Real.log n)
    (hL : Real.log n ≤ 679.082)
    (hbudget :
      3 * compactEvenGamma quarterStairTest + (∑ m ∈ Finset.range 1202610, quarterStairWeight m) ≤
        643.5854733039)
    (hcross :
      ∀ p : ℕ,
        p.Prime →
          (663 / 2 : ℝ) ^ 2 < (p : ℝ) →
          (p : ℝ) ≤ (339.541 : ℝ) ^ 2 →
          4 * Real.sqrt p + 643.5854733039 <
            4 * (∑ m ∈ Finset.range 1202610 with m.minFac < p, quarterStairWeight m))
    (hend :
      4 * 339.541 + 643.5854733039 <
        4 *
          (∑ m ∈ Finset.range 1202610 with (m.minFac : ℝ) ≤ (339.541 : ℝ) ^ 2,
            quarterStairWeight m)) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < (1 / 4 : ℝ) * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  obtain ⟨he, hc, hs, h0, hnn, hR, hpos, K, hK, hF⟩ := quarter_stair_test_regular
  have hl : Real.log n ≤ 2 * (339.541 : ℝ) := hL.trans_eq (by norm_num only)
  exact
    quarter_ukt_witness_of_compact_prefix hn ho hu hGRH he hc hs h0 hnn hR
      (fun _ ↦ quarter_stair_test_tail) hK hF hpos hlower hl
      (fun p hp hl' hu ↦ (add_le_add (le_refl _) hbudget).trans_lt (hcross p hp hl' hu))
      ((add_le_add (le_refl _) hbudget).trans_lt hend)

end PseudoPrime.PrimeTestBounds.MillerRabin
