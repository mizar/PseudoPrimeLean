/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WeightedSumIntegral
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevLinearBound
import PseudoPrime.AnalyticNumberTheory.Arithmetic.LogWeightedDoubleSum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A fixed vertical line in the square-root coordinate -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At a positive coordinate u this primitive is one half of the
logarithmically weighted Mangoldt integral at u squared minus u squared
over two. The line of real part two is fixed for all arguments and the
right derivative gives the signed error divided by u. -/
noncomputable def psiSquarePrimitive (u : ℝ) : ℝ :=
  (((2 * Real.pi : ℝ)⁻¹ • ∫ t : ℝ, riemannZetaLogContourKernel (u ^ 2) (2 + t * Complex.I) : ℂ).re -
      u ^ 2) /
    2

/-- For u positive the signed slope is the Chebyshev error at u squared
divided by u. This form separates the monotone numerator from the
deterministic drift in the square-root variable. -/
noncomputable def psiSquareSlope (u : ℝ) : ℝ :=
  Chebyshev.psi (u ^ 2) / u - u

/-- For positive length h and starting position v, take the secant
slope of the fixed contour primitive from v to v plus h. Its absolute
value will be tested against a threshold before integration. -/
noncomputable def psiSquareSecant (h v : ℝ) : ℝ :=
  (psiSquarePrimitive (v + h) - psiSquarePrimitive v) / h

/-- For every positive u the contour primitive agrees with the
arithmetic expression. Use the existing Mellin integral at two and
take its real part, with no zero location assumption. -/
theorem psiSquarePrimitive_eq {u : ℝ} (hu : 0 < u) :
    psiSquarePrimitive u = (Arithmetic.logWeightedMangoldtSum (u ^ 2) - u ^ 2) / 2 := by
  have hi := logWeightedMangoldtSum_eq_integral (pow_pos hu 2) (by norm_num only : (1 : ℝ) < 2)
  rw [Complex.ofReal_ofNat] at hi
  rw [psiSquarePrimitive, ← hi, Complex.ofReal_re]

/-- On a right neighborhood of u positive the floors of v squared and
u squared agree. The two existing logarithmic difference bounds then
give equality and describe the primitive on this neighborhood. -/
private theorem psi_square_formula {u v : ℝ} (hu : 0 < u) (hv : u ≤ v)
    (hf : v ^ 2 < ↑⌊u ^ 2⌋₊ + (1 : ℝ)) :
    psiSquarePrimitive v =
      (Arithmetic.logWeightedMangoldtSum (u ^ 2) +
            Chebyshev.psi (u ^ 2) * (2 * Real.log v - 2 * Real.log u) -
          v ^ 2) /
        2 := by
  have hv0 := hu.trans_le hv
  have hs := pow_le_pow_left₀ hu.le hv 2
  have he := Nat.floor_eq_on_Ico ⌊u ^ 2⌋₊ (v ^ 2) ⟨(Nat.floor_le (sq_nonneg u)).trans hs, hf⟩
  have hp : Chebyshev.psi (v ^ 2) = Chebyshev.psi (u ^ 2) := by
    rw [Chebyshev.psi_eq_psi_coe_floor (v ^ 2), he, ← Chebyshev.psi_eq_psi_coe_floor (u ^ 2)]
  have hh := Arithmetic.logWeightedMangoldtSum_difference_bounds (pow_pos hu 2) hs
  rw [hp, Real.log_div (pow_pos hv0 2).ne' (pow_pos hu 2).ne', Real.log_pow, Real.log_pow,
    Nat.cast_ofNat] at hh
  rw [psiSquarePrimitive_eq hv0, sub_eq_iff_eq_add'.mp (le_antisymm hh.2 hh.1)]

/-- On every positive coordinate the contour primitive has the
signed slope as its right derivative. Work with a fixed finite prefix
locally so the value at a prime power is included. -/
theorem psiSquarePrimitive_right {u : ℝ} (hu : 0 < u) :
    HasDerivWithinAt psiSquarePrimitive (psiSquareSlope u) (Set.Ici u) u := by
  have hd :=
    ((((Real.hasDerivAt_log hu.ne').const_mul 2).sub_const (2 * Real.log u) |>.const_mul
                (Chebyshev.psi (u ^ 2)) |>.const_add
              (Arithmetic.logWeightedMangoldtSum (u ^ 2))).sub
          ((hasDerivAt_id' u).pow 2)).div_const
      2
  have ht := Nat.lt_floor_add_one (u ^ 2)
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at hd
  rw [show psiSquareSlope u = (Chebyshev.psi (u ^ 2) * (2 * u⁻¹) - 2 * u) / 2
      by
      rw [psiSquareSlope, div_eq_mul_inv]
      ring]
  apply hd.hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((continuousAt_id.pow 2).eventually (gt_mem_nhds ht))] with v hv hh
    exact psi_square_formula hu hv hh
  · exact psi_square_formula hu le_rfl ht

/-- The contour primitive is continuous on every interval with
positive left endpoint. Compose the continuous logarithmic ramp
formula with log of the square. -/
theorem psiSquarePrimitive_continuousOn {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ContinuousOn psiSquarePrimitive (Set.Icc a b) := by
  let g : ℝ → ℝ := fun t => Real.log (t ^ 2)
  have hg : ContinuousOn g (Set.Icc a b) :=
    (continuousOn_id.pow 2).log fun _ ht => (pow_pos (ha.trans_le ht.1) 2).ne'
  have hm : Set.MapsTo g (Set.Icc a b) (Set.Icc (g a) (g b)) := by
    intro t ht
    have h := ha.trans_le ht.1
    exact
      ⟨Real.log_le_log (pow_pos ha 2) (pow_le_pow_left₀ ha.le ht.1 2),
        Real.log_le_log (pow_pos h 2) (pow_le_pow_left₀ h.le ht.2 2)⟩
  have h := (Arithmetic.continuousOn_logWeighted_exp _ _).comp hg hm
  apply ((h.sub (continuousOn_id.pow 2)).div_const 2).congr
  intro t ht
  rw [psiSquarePrimitive_eq (ha.trans_le ht.1)]
  simp only [Pi.pow_apply, Pi.sub_apply, Function.comp_apply, g, id_eq,
    Real.exp_log (pow_pos (ha.trans_le ht.1) 2)]

/-- At a positive u, the norm of the signed slope is the normalized
absolute Chebyshev error. This identity converts upper bounds between
the ordinary and square-root coordinates. -/
theorem psiSquareSlope_abs {u : ℝ} (hu : 0 < u) :
    |psiSquareSlope u| = |Chebyshev.psi (u ^ 2) - u ^ 2| / Real.sqrt (u ^ 2) := by
  rw [psiSquareSlope, Real.sqrt_sq hu.le, div_sub' hu.ne', ← sq, abs_div, abs_of_pos hu]

/-- The global linear bound and positivity of psi show that the
absolute signed slope is at most the coordinate. This fixes the
interval on which a large error must be visible. -/
theorem psiSquareSlope_le {u : ℝ} (hu : 0 < u) : |psiSquareSlope u| ≤ u := by
  rw [psiSquareSlope_abs hu, Real.sqrt_sq hu.le, div_le_iff₀ hu, ← sq, abs_le]
  have hs := sq_nonneg u
  have hp := Arithmetic.psi_le_111 hs
  exact ⟨by linarith only [Chebyshev.psi_nonneg (u ^ 2)], by linarith only [hp, hs]⟩

/-- If v is at least u and both are positive, the signed slope
can decrease by at most 211 over 100 times the displacement.
Use monotonicity of psi and its unconditional linear bound at u. -/
theorem psiSquareSlope_step {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    psiSquareSlope u ≤ psiSquareSlope v + 211 / 100 * (v - u) := by
  have hv := hu.trans_le huv
  have hm := Chebyshev.psi_mono (pow_le_pow_left₀ hu.le huv 2)
  have hl :=
    (Arithmetic.psi_le_111 (sq_nonneg u)).trans
      (mul_le_mul_of_nonneg_left
        (show u ^ 2 ≤ u * v by
          rw [sq]
          exact mul_le_mul_of_nonneg_left huv hu.le)
        (by norm_num only : (0 : ℝ) ≤ 111 / 100))
  rw [psiSquareSlope, psiSquareSlope, sub_le_iff_le_add, div_le_iff₀ hu]
  apply (mul_le_mul_iff_of_pos_right hv).mp
  rw [mul_right_comm _ u v, add_mul, add_mul _ _ v, sub_mul, div_mul_cancel₀ _ hv.ne']
  linarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr huv),
    mul_le_mul_of_nonneg_right hm hu.le]

/-- The integral of an affine function starting at v equals its
midpoint value times the length. Differentiate the polynomial to
use this expression as the comparison function for the primitive. -/
private theorem psi_affine_integral (v C D t : ℝ) :
    HasDerivAt (fun z : ℝ => (z - v) * (C + D * (v + z) / 2)) (C + D * t) t := by
  have h :=
    ((hasDerivAt_id' t).sub_const v).mul
      (((((hasDerivAt_id' t).const_add v).const_mul D).div_const 2).const_add C)
  convert h using 1
  ring

/-- Let v and h be positive. If k times the signed error on the
interval is bounded above by C plus D times the coordinate, then
k times the secant is bounded by the same line at the midpoint.
Only right derivatives are needed, even at jumps of psi. -/
theorem psiSquareSecant_le_affine {v h k C D : ℝ} (hv : 0 < v) (hh : 0 < h)
    (hbound : ∀ t ∈ Set.Icc v (v + h), k * psiSquareSlope t ≤ C + D * t) :
    k * psiSquareSecant h v ≤ C + D * (v + (v + h)) / 2 := by
  let f := fun t => k * (psiSquarePrimitive t - psiSquarePrimitive v)
  have hf : ContinuousOn f (Set.Icc v (v + h)) :=
    continuousOn_const.mul ((psiSquarePrimitive_continuousOn hv _).sub continuousOn_const)
  have hd : ∀ t ∈ Set.Ico v (v + h), HasDerivWithinAt f (k * psiSquareSlope t) (Set.Ici t) t :=
    fun t ht => ((psiSquarePrimitive_right (hv.trans_le ht.1)).sub_const _).const_mul k
  have hb := psi_affine_integral v C D
  have h0 : f v ≤ (v - v) * (C + D * (v + v) / 2) := by
    dsimp only [f]
    rw [sub_self, mul_zero, sub_self, zero_mul]
  have hle :=
    image_le_of_deriv_right_le_deriv_boundary hf hd h0
      (fun t _ => (hb t).continuousAt.continuousWithinAt) (fun t _ => (hb t).hasDerivWithinAt)
      (fun t ht => hbound t ⟨ht.1, ht.2.le⟩) (x := v + h) ⟨le_add_of_nonneg_right hh.le, le_rfl⟩
  rw [add_sub_cancel_left, mul_comm h] at hle
  rw [psiSquareSecant, ← mul_div_assoc, div_le_iff₀ hh]
  exact hle

/-- At every v at least u positive, the secant over length h positive
bounds the signed slope at u with loss 211 over 100 times the distance
to the midpoint. Apply the affine comparison to the negated slope. -/
theorem psiSquareSecant_right {u v h : ℝ} (hu : 0 < u) (huv : u ≤ v) (hh : 0 < h) :
    psiSquareSlope u ≤ psiSquareSecant h v + 211 / 100 * (v - u + h / 2) := by
  have he :=
    psiSquareSecant_le_affine (hu.trans_le huv) hh (k := -1) (C :=
      -psiSquareSlope u - 211 / 100 * u) (D := 211 / 100)
      (fun _ ht => by linarith only [psiSquareSlope_step hu (huv.trans ht.1)])
  linarith only [he]

/-- If the secant lies entirely to the left of u, its negative
controls the negative signed slope at u. Apply the one-sided estimate
with the comparison point at the right end of the displacement. -/
theorem psiSquareSecant_left {u v h : ℝ} (hv : 0 < v) (hvu : v + h ≤ u) (hh : 0 < h) :
    -psiSquareSlope u ≤ -psiSquareSecant h v + 211 / 100 * (u - v - h / 2) := by
  have he :=
    psiSquareSecant_le_affine hv hh (k := 1) (C := psiSquareSlope u + 211 / 100 * u) (D :=
      -(211 / 100))
      (fun _ ht => by linarith only [psiSquareSlope_step (hv.trans_le ht.1) (ht.2.trans hvu)])
  linarith only [he]

/-- A bound on all normalized errors over the squared interval
implies the same bound for the absolute secant at v of positive
length h. Apply both signs of the constant affine comparison. -/
theorem psiSquareSecant_le {v h M : ℝ} (hv : 0 < v) (hh : 0 < h)
    (hm : ∀ t ∈ Set.Icc v (v + h), |psiSquareSlope t| ≤ M) : |psiSquareSecant h v| ≤ M := by
  have he :=
    psiSquareSecant_le_affine hv hh (k := 1) (C := M) (D := 0)
      (fun t ht => by linarith only [(abs_le.mp (hm t ht)).2])
  have hf :=
    psiSquareSecant_le_affine hv hh (k := -1) (C := M) (D := 0)
      (fun t ht => by linarith only [(abs_le.mp (hm t ht)).1])
  exact abs_le.mpr ⟨by linarith only [hf], by linarith only [he]⟩

/-- For positive h the secant is continuous on any interval with
positive left endpoint. Both translates stay inside the domain of
continuity of the primitive. This gives integrability of its excess. -/
theorem psiSquareSecant_continuousOn {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (b : ℝ) :
    ContinuousOn (psiSquareSecant h) (Set.Icc a b) := by
  have hm : Set.MapsTo (fun v => v + h) (Set.Icc a b) (Set.Icc (a + h) (b + h)) := fun _ ht =>
    ⟨add_le_add_left ht.1 h, add_le_add_left ht.2 h⟩
  have ht :=
    (psiSquarePrimitive_continuousOn (add_pos ha hh) _).comp
      (continuousOn_id.add continuousOn_const) hm
  exact (ht.sub (psiSquarePrimitive_continuousOn ha b)).div_const h

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
