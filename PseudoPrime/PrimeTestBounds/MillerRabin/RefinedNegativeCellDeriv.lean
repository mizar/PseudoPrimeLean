/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineBernsteinBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison

/-! # Derivatives of the reflected negative Appendix A subcells -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Inside a negative clipped subcell, differentiating the reflected envelope
uses the clipped Bernstein slope multiplied by minus the physical grid rate. -/
theorem hasDerivAt_reflected_clip_cell {fine : Finset ℕ} {j k n : ℕ} (hj : j < 578560)
    (hn : n = if j ∈ fine then 128 else 1) (hk : k < n) {e S x : ℝ} (hu : S - x < 0)
    (hl : (k : ℝ) / n < 10240 * (S - x - e + 13 / 2) - j)
    (hr : 10240 * (S - x - e + 13 / 2) - j < ((k : ℝ) + 1) / n) :
    HasDerivAt (fun y ↦ refinedSplineClipKernel fine e (S - y))
      (refinedClipSlope j (k / (n : ℝ)) ((k + 1 : ℝ) / n)
          ((n : ℝ) * (10240 * (S - x - e + 13 / 2) - j) - k) *
        (-(10240 * (n : ℝ))))
      x := by
  let z (y : ℝ) := 10240 * (S - y - e + 13 / 2) - j
  let v (y : ℝ) := (n : ℝ) * z y - k
  have hz : HasDerivAt z (-10240) x := by
    have h₁ := ((hasDerivAt_id' x).const_sub S).sub_const e
    have h := ((h₁.add_const (13 / 2)).const_mul 10240).sub_const (j : ℝ)
    convert h using 1
    ring
  have hv : HasDerivAt v (-(10240 * (n : ℝ))) x := by
    convert (hz.const_mul (n : ℝ)).sub_const (k : ℝ) using 1
    ring
  have hcomp := (hasDerivAt_refined_clip_subcell j (k / (n : ℝ)) ((k + 1 : ℝ) / n) (v x)).comp x hv
  apply hcomp.congr_of_eventuallyEq
  have hc : Continuous z := by
    dsimp only [z]; fun_prop
  have hs : Continuous (fun y : ℝ ↦ S - y) := continuous_const.sub continuous_id'
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hl,
    (isOpen_lt hc continuous_const).mem_nhds hr, (isOpen_lt hs continuous_const).mem_nhds hu] with y
    hyl hyr hy
  have hcoord : ((j : ℝ) + z y) / 10240 - 13 / 2 + e = S - y := by
    dsimp only [z]
    ring
  have he :=
    refined_spline_clip_kernel_on_subcell hj hn hk hyl.le hyr
      (by
        rw [hcoord]; exact hy)
  rw [hcoord] at he
  exact he

/-- The slope on a reflected clipped subcell differentiates to its
curvature multiplied by the square of the physical grid rate. -/
theorem hasDerivAt_reflected_clip_slope (j : ℕ) (a b S e x N : ℝ) (k : ℝ) :
    let v (y : ℝ) := N * (10240 * (S - y - e + 13 / 2) - j) - k
    HasDerivAt (fun y ↦ refinedClipSlope j a b (v y) * (-(10240 * N)))
      (refinedClipCurvature j a b (v x) * (10240 * N) ^ 2) x := by
  let v (y : ℝ) := N * (10240 * (S - y - e + 13 / 2) - j) - k
  have hv : HasDerivAt v (-(10240 * N)) x := by
    have h₁ := ((hasDerivAt_id' x).const_sub S).sub_const e
    have h₂ := ((h₁.add_const (13 / 2)).const_mul 10240).sub_const (j : ℝ)
    convert (h₂.const_mul N).sub_const k using 1
    ring
  have hp := ((hasDerivAt_refined_clip_slope j a b (v x)).comp x hv).mul_const (-(10240 * N))
  change HasDerivAt (fun y ↦ refinedClipSlope j a b (v y) * (-(10240 * N))) _ x
  convert hp using 1
  · funext y
    rw [Function.comp_apply]
  · ring

/-- The reflected derivative on a negative subcell, extended to the
endpoints in its unit coordinate. -/
noncomputable def refinedNegSlope (j k : ℕ) (t : ℝ) : ℝ :=
  let n := (refinedAppendixDivisions j : ℝ)
  refinedClipSlope j (k / n) ((k + 1) / n) t * (-(10240 * n))

/-- The slope extension agrees with the derivative of the actual
reflected residual on the open negative subcell. -/
theorem hasDerivAt_refined_neg_slope {j k : ℕ} (hj : j < 578560)
    (hk : k < refinedAppendixDivisions j) {S x : ℝ} (hu : S - x < 0)
    (hl : (k : ℝ) / refinedAppendixDivisions j < 10240 * (S - x - 155 / 10 ^ 8 + 13 / 2) - j)
    (hr :
      10240 * (S - x - 155 / 10 ^ 8 + 13 / 2) - j < ((k : ℝ) + 1) / refinedAppendixDivisions j) :
    HasDerivAt (fun y ↦ refinedAppendixRemainder (S - y))
      (refinedNegSlope j k
        ((refinedAppendixDivisions j : ℝ) * (10240 * (S - x - 155 / 10 ^ 8 + 13 / 2) - j) - k))
      x := by
  let n := refinedAppendixDivisions j
  have h :=
    hasDerivAt_reflected_clip_cell (fine := refinedGainCells.toFinset) (n := n) hj rfl hk hu hl hr
  apply h.congr_of_eventuallyEq
  have hs : Continuous (fun y : ℝ ↦ S - y) := continuous_const.sub continuous_id'
  filter_upwards [(isOpen_lt hs continuous_const).mem_nhds hu] with y hy
  rw [refinedAppendixRemainder, ite_eq_right (not_le_of_gt hy), sub_zero, refinedAppendixEnvelope]

/-- The two endpoint slopes use the first and last clipped control
differences, scaled by the reflected physical width. -/
theorem refined_neg_slope_endpoints (j k : ℕ) :
    let n := (refinedAppendixDivisions j : ℝ)
    let c := refinedClipControls j (k / n) ((k + 1) / n)
    let scale := -(3 * n) / (6 * (10 ^ 15) ^ 2)
    refinedNegSlope j k 0 = scale * (c.2.1 - c.1) ∧
      refinedNegSlope j k 1 = scale * (c.2.2.2 - c.2.2.1) := by
  let n := (refinedAppendixDivisions j : ℝ)
  let c := refinedClipControls j (k / n) ((k + 1) / n)
  rcases he : refinedClipControls j (k / n) ((k + 1) / n) with ⟨p, q, r, t⟩
  obtain ⟨h₀, h₁⟩ := cubicBernsteinSlope_endpoints p q r t
  change
    refinedClipSlope j (k / n) ((k + 1) / n) 0 * (-(10240 * n)) =
        (-(3 * n) / (6 * (10 ^ 15) ^ 2)) * (c.2.1 - c.1) ∧
      refinedClipSlope j (k / n) ((k + 1) / n) 1 * (-(10240 * n)) =
        (-(3 * n) / (6 * (10 ^ 15) ^ 2)) * (c.2.2.2 - c.2.2.1)
  simp only [refinedClipSlope, c, he, h₀, h₁]
  constructor <;> ring

/-- The local Bernstein coordinate of a reflected negative subcell. -/
noncomputable def refinedNegRefCoord (S : ℝ) (j k : ℕ) (x : ℝ) : ℝ :=
  (refinedAppendixDivisions j : ℝ) * (10240 * (S - x - 155 / 10 ^ 8 + 13 / 2) - j) - k

/-- The continuous slope model for the reflected negative subcell. -/
noncomputable def refinedNegRefSlope (S : ℝ) (j k : ℕ) (x : ℝ) : ℝ :=
  refinedNegSlope j k (refinedNegRefCoord S j k x)

/-- The continuous curvature model for the reflected negative subcell. -/
noncomputable def refinedNegRefCurvature (S : ℝ) (j k : ℕ) (x : ℝ) : ℝ :=
  let n := (refinedAppendixDivisions j : ℝ)
  refinedClipCurvature j (k / n) ((k + 1) / n) (refinedNegRefCoord S j k x) * (10240 * n) ^ 2

/-- Both local derivative extensions are continuous, and the slope
extension differentiates to the curvature everywhere. -/
theorem refined_neg_ref_models (S : ℝ) (j k : ℕ) :
    Continuous (refinedNegRefSlope S j k) ∧
      Continuous (refinedNegRefCurvature S j k) ∧
      ∀ x, HasDerivAt (refinedNegRefSlope S j k) (refinedNegRefCurvature S j k x) x := by
  have hd (x : ℝ) : HasDerivAt (refinedNegRefSlope S j k) (refinedNegRefCurvature S j k x) x :=
    hasDerivAt_reflected_clip_slope j _ _ S (155 / 10 ^ 8) x (refinedAppendixDivisions j) k
  refine ⟨continuous_iff_continuousAt.mpr (fun x ↦ (hd x).continuousAt), ?_, hd⟩
  unfold refinedNegRefCurvature
  dsimp only
  simp only [refinedClipCurvature, refinedNegRefCoord, cubicBernsteinCurvature]
  fun_prop

/-- For any complete negative subcell, the continuous slope model is
the derivative of the reflected remainder on the open interval. -/
theorem hasDerivAt_refined_neg_full_model {j k : ℕ} (hj : j < 66559)
    (hk : k < refinedAppendixDivisions j) (S : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (S - (refinedNegNode j k + refinedNegWidth j)) (S - refinedNegNode j k)) :
    HasDerivAt (fun y ↦ refinedAppendixRemainder (S - y)) (refinedNegRefSlope S j k x) x := by
  let n := refinedAppendixDivisions j
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hs :
    refinedNegNode j k + refinedNegWidth j =
      155 / 10 ^ 8 - 13 / 2 + ((j : ℝ) + ((k : ℝ) + 1) / n) / 10240 := by
    dsimp only [refinedNegNode, refinedNegWidth, n]
    field_simp [show (refinedAppendixDivisions j : ℝ) ≠ 0 from hn.ne']; ring
  have hlo : refinedNegNode j k < S - x := by linarith only [hx.2]
  have hhi : S - x < refinedNegNode j k + refinedNegWidth j := by linarith only [hx.1]
  rw [hs] at hhi
  have hkR : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
  have hjR : (j : ℝ) ≤ 66558 := by exact_mod_cast (show j ≤ 66558 by omega)
  have hfrac := (div_le_one hn).mpr hkR
  have hu : S - x < 0 := by linarith only [hhi, hfrac, hjR]
  have hl : (k : ℝ) / n < 10240 * (S - x - 155 / 10 ^ 8 + 13 / 2) - j := by
    dsimp only [refinedNegNode] at hlo
    linarith only [hlo]
  have hr : 10240 * (S - x - 155 / 10 ^ 8 + 13 / 2) - j < ((k : ℝ) + 1) / n := by
    linarith only [hhi]
  exact hasDerivAt_refined_neg_slope (show j < 578560 by omega) hk hu hl hr

end PseudoPrime.PrimeTestBounds.MillerRabin
