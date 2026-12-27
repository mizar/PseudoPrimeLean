/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Compat.Exponential
public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiLeeNosal
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineConvolution
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineBaseMass
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineBaseMass
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineTranslation
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePrefixConvolution
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineZetaTest
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Scalar comparison for the spline conductor bound -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At a positive quadratic cutoff, a scaled error below the prime-sum
margin forces a rejecting prime. This form uses an error comparison at the
actual cutoff and supplies the weak bound needed at numerical endpoints. -/
theorem spline_witness_of_scaled_gap {n : ℕ} {d A N J P E : ℝ} (hd : 0 < d)
    (hmargin : A ≤ J - 2 * N / (3 * Real.sqrt d)) (hL₀ : 0 < Real.log n)
    (herror :
      let S := Real.log (d * Real.log n ^ 2)
      E * Real.exp (-S / 2) < A)
    (hBounds :
      let X := d * Real.log n ^ 2
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (p : ZMod n)) →
        P ≤ 2 * N * Real.log n / 3 ∧ J * Real.sqrt X - E ≤ P) :
    HasRejectingPrime n (d * Real.log n ^ 2) := by
  let L := Real.log (n : ℝ)
  let X := d * L ^ 2
  let S := Real.log X
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hroot : Real.sqrt X = Real.sqrt d * L := by
    dsimp only [X]
    rw [Real.sqrt_mul hd.le, Real.sqrt_sq hL₀.le]
  have hX : 0 < X := mul_pos hd (sq_pos_of_pos hL₀)
  have hsq : Real.exp (S / 2) ^ 2 = X := by
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, show 2 * (S / 2) = S by ring]
    exact Real.exp_log hX
  have hweight : Real.exp (-S / 2) = (Real.sqrt X)⁻¹ := by
    rw [neg_div, Real.exp_neg, ← hsq, Real.sqrt_sq (Real.exp_nonneg _)]
  change E * Real.exp (-S / 2) < A at herror
  rw [hweight, ← div_eq_mul_inv] at herror
  have hgap' := (div_lt_iff₀ (Real.sqrt_pos.mpr hX)).mp herror
  have hscale := mul_le_mul_of_nonneg_right hmargin (Real.sqrt_nonneg X)
  have he : 2 * N / (3 * Real.sqrt d) * Real.sqrt X = 2 * N * L / 3 := by
    rw [hroot, div_mul_eq_mul_div, ← mul_assoc, ← div_div, mul_comm (2 * N) (Real.sqrt d),
      mul_assoc, mul_div_assoc, mul_comm (Real.sqrt d), mul_div_cancel_right₀ _ hs.ne']
  rw [sub_mul, he] at hscale
  by_contra hn
  have hp (p : ℕ) (hp : p.Prime) (hle : (p : ℝ) ≤ X) :
    PrimeTest.StrongMillerRabinPass n (p : ZMod n) := not_not.mp (fun hf ↦ hn ⟨p, hp, hle, hf⟩)
  obtain ⟨hu, hl⟩ := hBounds hp
  linarith only [hu, hl, hscale, hgap']

end PseudoPrime.PrimeTestBounds.MillerRabin

end

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The selected negative cells for the Appendix A refinement.
Cells outside this list keep their original controls. -/
private def refinedGainCells : List ℕ :=
  [8, 27, 342, 934, 1728, 2709, 3998, 5222, 6345, 7546, 8835, 10033, 11123, 12411, 13727, 15508,
    16299, 16530, 19643, 19945, 21252, 21768, 23674, 24469, 26179, 26905, 29625, 30682, 34453,
    35408, 41115, 44695]

/-- Sum the scaled control improvements over the 128 dyadic subcells,
weighted by the rational exponential bound at the parent cell's right endpoint. -/
private def refinedCellGain : ℕ → ℚ :=
  let controls := refinedPrefixControls 66560
  fun j ↦
  let (a, b, c, d) := controls j
  let gain :=
    (((List.range 128).map (fun i : ℕ ↦ cubicRefinementNumerator a b c d i)).sum : ℚ) /
      (3 * 128 ^ 3)
  splineExpTaylor (13 / 4 - ((j : ℚ) + 1) / 20480) 31 * gain

/-- Summing the integer numerators before scaling gives the same total
as summing the individual rational subcell gains. -/
private theorem refined_gain_numerator_sum (a b c d : ℤ) (cells : List ℕ) :
    (((cells.map fun (i : ℕ) ↦ cubicRefinementNumerator a b c d (i : ℤ)).sum : ℤ) : ℚ) /
        (3 * 128 ^ 3) =
      (cells.map
          (fun (i : ℕ) ↦
            cubicRefinementGain a b c d ((i : ℚ) / 128) (((i : ℚ) + 1) / 128))).sum := by
  induction cells with
  | nil => simp only [List.map_nil, List.sum_nil, Int.cast_zero, zero_div]
  | cons i cells ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    rw [add_div, ih, cubic_refinement_numerator_eq, Int.cast_natCast]

/-- The executable integer accumulation equals the weighted rational
sum used in the subcell integration proof. -/
private theorem refined_cell_gain_eq (j : ℕ) :
    refinedCellGain j =
      let (a, b, c, d) := refinedPrefixControls 66560 j
      splineExpTaylor (13 / 4 - ((j : ℚ) + 1) / 20480) 31 *
        ((List.range 128).map
            (fun (i : ℕ) ↦
              cubicRefinementGain a b c d ((i : ℚ) / 128) (((i : ℚ) + 1) / 128))).sum := by
  unfold refinedCellGain
  rcases refinedPrefixControls 66560 j with ⟨a, b, c, d⟩
  dsimp only
  rw [refined_gain_numerator_sum]

/-- Rational lower estimate for the contribution of the selected refinements
to the main weighted integral, with the grid width and control scale applied. -/
def refinedSplineMassGain : ℚ :=
  (refinedGainCells.map refinedCellGain).sum / (4 * 128 * 10240 * (6 * 10240 * (10 ^ 15 : ℚ) ^ 2))

/-- The weighted gain on one normalized subcell before applying its
physical width and the integer control scale. -/
private noncomputable def refinedSubcellIntegral (j i : ℕ) : ℝ :=
  let (a, b, c, d) := refinedSplineControls j
  let x : ℝ := (i : ℝ) / 128
  let y : ℝ := ((i : ℝ) + 1) / 128
  let H (t : ℝ) :=
    cubicBernstein (splineLowerControl a) (splineLowerControl b) (splineLowerControl c)
      (splineLowerControl d) ((1 - t) * x + t * y)
  let K (t : ℝ) :=
    cubicBernstein (splineLowerControl (cubicBlossom a b c d x x x))
      (splineLowerControl (cubicBlossom a b c d x x y))
      (splineLowerControl (cubicBlossom a b c d x y y))
      (splineLowerControl (cubicBlossom a b c d y y y)) t
  ∫ t in (0 : ℝ)..1,
    Real.exp (-((-13 / 2 : ℝ) + ((j : ℝ) + ((i : ℝ) + t) / 128) / 10240) / 2) * (K t - H t)

/-- The list enumerator in the refinement certificate gives the usual
finite sum over the same subcells. -/
private theorem rational_sum_map_range (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Finset.sum_range_succ, ih]

/-- A single subcell contributes at least its rational control increment
times one quarter of the Taylor lower bound for its parent cell's weight. -/
private theorem refined_subcell_integral_lower {j i : ℕ} (hj : j < 66560) (hi : i < 128) :
    let (a, b, c, d) := refinedPrefixControls 66560 j
    (splineExpTaylor (13 / 4 - ((j : ℚ) + 1) / 20480) 31 : ℝ) *
          (cubicRefinementGain a b c d ((i : ℚ) / 128) (((i : ℚ) + 1) / 128) : ℝ) /
        4 ≤
      refinedSubcellIntegral j i := by
  rw [refined_prefix_controls_eq hj (by decide)]
  unfold refinedSubcellIntegral
  rcases refinedSplineControls j with ⟨a, b, c, d⟩
  have hi' : (i : ℝ) + 1 ≤ 128 := by exact_mod_cast Nat.succ_le_of_lt hi
  have hi₀ : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hx : (((i : ℚ) / 128 : ℚ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Set.mem_Icc]
    constructor <;> linarith only [hi', hi₀]
  have hy : ((((i : ℚ) + 1) / 128 : ℚ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat,
      Set.mem_Icc]
    constructor <;> linarith only [hi', hi₀]
  let w (t : ℝ) := Real.exp (-((-13 / 2 : ℝ) + ((j : ℝ) + ((i : ℝ) + t) / 128) / 10240) / 2)
  have hw : Continuous w := by
    unfold w; fun_prop
  have hm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (splineExpTaylor (13 / 4 - ((j : ℚ) + 1) / 20480) 31 : ℝ) ≤ w t :=
    refined_cell_exp_weight hj (by linarith only [hi', ht.2])
  simpa only [Rat.cast_intCast, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_natCast,
    Rat.cast_ofNat, w] using cubic_refinement_rat_integral a b c d _ _ hx hy w hw hm

/-- Total weighted integral gain from the selected subcells, with the
physical subcell width and the integer control scale applied. -/
noncomputable def refinedSplineGainIntegral : ℝ :=
  (refinedGainCells.map (fun j ↦ ((List.range 128).map (refinedSubcellIntegral j)).sum)).sum /
    (128 * 10240 * (6 * 10240 * (10 ^ 15 : ℝ) ^ 2))

/-- A constant weight and the factor one quarter commute with summation,
so pointwise subcell lower bounds add to a lower bound for the cell. -/
private theorem refined_sum_gain {α : Type*} {l : List α} {f g : α → ℝ} {w : ℝ}
    (h : ∀ i ∈ l, w * f i / 4 ≤ g i) : w * (l.map f).sum / 4 ≤ (l.map g).sum := by
  have hs : (l.map (fun i ↦ (w / 4) * f i)).sum ≤ (l.map g).sum :=
    List.sum_le_sum (fun i hi ↦ (show w / 4 * f i = w * f i / 4 by ring).le.trans (h i hi))
  rw [List.sum_map_mul_left, div_mul_eq_mul_div] at hs
  exact hs

/-- Exact rational arithmetic bounds the total gain in the weighted
integrals of all selected subcells. -/
theorem refined_spline_mass_gain_le : (refinedSplineMassGain : ℝ) ≤ refinedSplineGainIntegral := by
  have hj (j : ℕ) (h : j ∈ refinedGainCells) : j < 66560 := by
    have hb : refinedGainCells.all (fun k ↦ decide (k < 66560)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hb j h)
  have hcell (j : ℕ) (hj' : j ∈ refinedGainCells) :
    (refinedCellGain j : ℝ) / 4 ≤ ((List.range 128).map (refinedSubcellIntegral j)).sum := by
    rw [refined_cell_gain_eq]
    rcases he : refinedPrefixControls 66560 j with ⟨a, b, c, d⟩
    simp only [Rat.cast_mul, Rat.cast_list_sum, List.map_map]
    apply refined_sum_gain
    intro i hi
    have h := refined_subcell_integral_lower (hj j hj') (List.mem_range.mp hi)
    rw [he] at h
    exact h
  have h := refined_sum_gain (w := 1) (fun j hj' ↦ by simpa only [one_mul] using hcell j hj')
  rw [one_mul] at h
  unfold refinedSplineMassGain refinedSplineGainIntegral
  simp only [Rat.cast_div, Rat.cast_list_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
    List.map_map]
  rw [show
      (4 * 128 * 10240 * (6 * 10240 * (10 ^ 15 : ℝ) ^ 2)) =
        4 * (128 * 10240 * (6 * 10240 * (10 ^ 15 : ℝ) ^ 2))
      by ring,
    ← div_div]
  exact div_le_div_of_nonneg_right h (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
