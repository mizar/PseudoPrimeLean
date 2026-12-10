/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineTranslation
import PseudoPrime.Analysis.ExponentialTaylorCertificates
import all PseudoPrime.Analysis.ExponentialTaylorCertificates
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import Mathlib.Tactic.Linarith

/-! # Rational comparison for the translated refined mass -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A five-term reciprocal Taylor bound at half the selected shift gives
the rational exponential factor used in the mass comparison. -/
private theorem refined_shift_exp_lower :
    (0.99999922500030031242241928 : ℝ) ≤ Real.exp (-(155 / 10 ^ 8) / 2) := by
  have h :=
    PseudoPrime.Analysis.gamma_exp_taylor_lower_valid (t := 155 / (2 * 10 ^ 8)) (n := 5)
      (by norm_num only) (by norm_num only)
  have hq :
    PseudoPrime.Analysis.gammaExpTaylorLower (155 / (2 * 10 ^ 8)) 5 =
      2048000000000000000000000000000000000000 / 2048001587200615040158885364117376209717 := by
    decide +kernel
  rw [hq] at h
  have he : -((155 / (2 * 10 ^ 8) : ℚ) : ℝ) = -(155 / 10 ^ 8) / 2 := by norm_num only
  rw [he] at h
  exact
    (show
          (0.99999922500030031242241928 : ℝ) ≤
            ((2048000000000000000000000000000000000000 / 2048001587200615040158885364117376209717 :
                ℚ) :
              ℝ)
          by norm_num only).trans
      h

/-- The exact boundary controls and the unshifted mass lower bound imply
the translated ratio. An offset `D` in the unshifted mass is multiplied
by the exponential shift factor. -/
theorem refined_translated_ratio_with_offset {N D : ℝ} (hN : 0 ≤ N) (hNmax : N ≤ 2.136181259672741)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hbase :
      1.28285503593114652655 * N ≤
        splineTranslatedMass (fun u ↦ ∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (u - v))
            (-13 / 2) 50 0 +
          D) :
    1.2828550359318288975508 * N <
      splineTranslatedMass (fun u ↦ ∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (u - v))
          (-13 / 2) 50 (155 / 10 ^ 8) +
        Real.exp (-(155 / 10 ^ 8) / 2) * D := by
  let e : ℝ := 155 / 10 ^ 8
  let w : ℝ := 0.99999922500030031242241928
  let q : ℝ := 6 * 10240 * (10 ^ 15) ^ 2
  let M : ℝ := 5447234946579561102899869800423
  let A : ℝ := 63139153392409262845109844402159978 / q
  let B : ℝ := 10240 * M / q
  let G : ℝ := (4 * A * e - 2 * B * e ^ 2 + A * e ^ 2 - (2 / 3) * B * e ^ 3) / 3
  let C₀ : ℝ := 1.28285503593114652655
  let C₁ : ℝ := 1.2828550359318288975508
  have ht :=
    refined_translated_mass_lower (e := e) (M := M) (by norm_num only [e]) (by norm_num only [e])
      (by norm_num only [M])
  rw [hcontrols] at ht
  dsimp only at ht
  have hshift :=
    ht (by norm_num only [M]) (by norm_num only [M]) (by norm_num only [M])
      (by norm_num only [M, e])
  have hc : 0 ≤ C₁ - w * C₀ := by norm_num only [C₁, w, C₀]
  have hr := mul_le_mul_of_nonneg_left hNmax hc
  have hcheck : (C₁ - w * C₀) * 2.136181259672741 < w * G := by
    norm_num only [C₁, C₀, w, G, A, B, M, q, e]
  have hpos : 0 ≤ C₀ * N + G :=
    add_nonneg (mul_nonneg (by norm_num only [C₀]) hN) (by norm_num only [G, A, B, M, q, e])
  calc
    C₁ * N = (C₁ - w * C₀) * N + w * C₀ * N := by ring
    _ < w * G + w * C₀ * N := add_lt_add_left (hr.trans_lt hcheck) _
    _ = w * (C₀ * N + G) := by ring
    _ ≤ Real.exp (-e / 2) * (C₀ * N + G) := mul_le_mul_of_nonneg_right refined_shift_exp_lower hpos
    _ ≤
        Real.exp (-e / 2) *
          (splineTranslatedMass
              (fun u ↦ ∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (u - v)) (-13 / 2) 50
              0 +
            D +
            G) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hbase G) (Real.exp_pos _).le
    _ ≤ _ := by
      change _ ≤ _ + Real.exp (-e / 2) * D
      rw [add_right_comm _ D G, mul_add]
      exact add_le_add_left hshift _

/-- With zero offset the translated lower bound is the pointwise-clipped
mass of the refined convolution. -/
theorem refined_translated_ratio_lower {N : ℝ} (hN : 0 ≤ N) (hNmax : N ≤ 2.136181259672741)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hbase :
      1.28285503593114652655 * N ≤
        splineTranslatedMass (fun u ↦ ∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (u - v))
          (-13 / 2) 50 0) :
    1.2828550359318288975508 * N <
      splineTranslatedMass (fun u ↦ ∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (u - v))
        (-13 / 2) 50 (155 / 10 ^ 8) := by
  simpa only [mul_zero, add_zero] using
    refined_translated_ratio_with_offset (D := 0) hN hNmax hcontrols
      (by simpa only [add_zero] using hbase)

/-- The four certified controls at the translated clipping point imply that
the jump `F(-e) - (-F(-e)/3)` lies strictly between zero and the Appendix A
error coefficient. The check evaluates the Bernstein cubic at a rational point. -/
theorem refined_translated_jump_sharp
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    let F (u : ℝ) := ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t)
    let e : ℝ := 155 / 10 ^ 8
    0 < 4 / 3 * F (-e) ∧ 4 / 3 * F (-e) < 1.37021 := by
  let u : ℝ := -(155 / 10 ^ 8)
  let s : ℝ := 1 + 10240 * u
  have h :=
    integral_refined_spline_cell (by decide : 66559 < 578560) (by norm_num only [s, u] : 0 ≤ s)
      (by norm_num only [s, u] : s ≤ 1)
  have hx : (((66559 : ℕ) : ℝ) + s) / 10240 - 13 / 2 = u := by norm_num only [s, u, Nat.cast_ofNat]
  rw [hcontrols, hx] at h
  dsimp only at h
  change
    0 < 4 / 3 * (∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t)) ∧
      4 / 3 * (∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t)) < 1.37021
  rw [h]
  constructor <;> norm_num only [cubicBernstein, s, u, Int.cast_ofNat]

/-- The sharp boundary comparison gives the jump bound used by the
existing Chebyshev envelope. -/
theorem refined_translated_jump_bounds
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    let F (u : ℝ) := ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t)
    let e : ℝ := 155 / 10 ^ 8
    0 < 4 / 3 * F (-e) ∧ 4 / 3 * F (-e) < 1.371 :=
  ⟨(refined_translated_jump_sharp hcontrols).1,
    (refined_translated_jump_sharp hcontrols).2.trans (by norm_num only)⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
