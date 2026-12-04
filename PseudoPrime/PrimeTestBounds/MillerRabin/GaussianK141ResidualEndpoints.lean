/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianMiddleCurvatureCheck
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianDirectMiddleRange
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK141LowerCharge
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianMiddleEulerLower
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianMiddleGammaUniform
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianMiddleTailBudget
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianMiddleTailBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianMiddleResidualProfile

/-! # K141 direct residual endpoint bounds -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The two K141 rational profiles share the coefficient translation at 20. -/
private def costRows : MiddleIntRow × MiddleIntRow :=
  middleInputRows BData 31 20 5 3 2 middleK141Scale

/-- Both K141 integer rows have positive common denominators. -/
private theorem cost_rows_pos : 0 < costRows.1.den ∧ 0 < costRows.2.den := by
  exact middle_input_rows_pos BData 31 20 5 3 2 middleK141Scale (by decide) (by decide) (by decide)

/-- The K141 endpoint residue computed at local offset `u / d`. -/
private def endpointValueAt (u : ℤ) (d j k l : ℕ) : ℚ :=
  middleEndpointLower (7215924929 / 10 ^ 10 - 3 / 8 / (519674416 / 10 ^ 9)) (61 / 1000)
    ((u : ℚ) / d + 20) (middleRowUpper costRows.1 31 u d) (middleRowUpper costRows.2 31 u d) j k l

/-- The rational K141 endpoint computation transfers to its analytic residual. -/
private theorem endpoint_le_at (u : ℤ) (d j k l : ℕ) (hd : 0 < d)
    (hj : (j : ℝ) / 80 = ((u : ℝ) / d + 20) / 2) (hk : (k : ℝ) / 80 = 2 * ((u : ℝ) / d + 20))
    (hl : (l : ℝ) / 80 = (2 - 1 / 2) * ((u : ℝ) / d + 20)) (hkp : 0 < middleTailExpDen k)
    (hlp : 0 < middleTailExpDen l) :
    (endpointValueAt u d j k l : ℝ) ≤
      gaussianMidResidual (7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale) 0 (61 / 1000)
        (middleResidualRates 2)
        (middleRatProfiles 2 (7 / 2) (middleK141Scale : ℝ) (middleK141Profile.map (Rat.castHom ℝ))
          ((middleMomentPoly middleK141Profile (5 / 2) 0).map (Rat.castHom ℝ)))
        ((u : ℝ) / d + 20) := by
  have hi :=
    middle_input_rows_eval BData 31 20 5 3 2 middleK141Scale (by decide) (by decide) (by decide)
      (by decide) ((u : ℝ) / d)
  norm_num only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] at hi
  have hu := middle_row_upper_le costRows.1 31 u d cost_rows_pos.1 (Int.natCast_pos.mpr hd) hi.1
  have hv := middle_row_upper_le costRows.2 31 u d cost_rows_pos.2 (Int.natCast_pos.mpr hd) hi.2
  have hU : 0 ≤ middleRowUpper costRows.1 31 u d :=
    div_nonneg (Int.cast_nonneg_iff.mpr (le_max_left _ _))
      (Int.cast_nonneg_iff.mpr cost_rows_pos.1.le)
  have hV : 0 ≤ middleRowUpper costRows.2 31 u d :=
    div_nonneg (Int.cast_nonneg_iff.mpr (le_max_left _ _))
      (Int.cast_nonneg_iff.mpr cost_rows_pos.2.le)
  have hx : (((u : ℚ) / d + 20 : ℚ) : ℝ) = (u : ℝ) / d + 20 := by
    simp only [Rat.cast_add, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_ofNat]
  have h :=
    middle_endpoint_lower_le (7215924929 / 10 ^ 10 - 3 / 8 / (519674416 / 10 ^ 9)) (61 / 1000)
      ((u : ℚ) / d + 20) _ _ 2 _ j k l (by decide +kernel) hU hV (hx ▸ hj) (hx ▸ hk) (hx ▸ hl) hkp
      hlp (hx ▸ hu) (hx ▸ hv)
  simpa only [endpointValueAt, hx, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat,
    gaussianDirectScale, middleK141Profile] using h

/-- The half-integer specialization used by the original K141 cells. -/
private abbrev endpointValue (u : ℤ) (j k l : ℕ) : ℚ :=
  endpointValueAt u 2 j k l

/-- The rational K141 endpoint computation transfers to its analytic residual. -/
private theorem endpoint_le (u : ℤ) (j k l : ℕ) (hj : (j : ℝ) / 80 = ((u : ℝ) / 2 + 20) / 2)
    (hk : (k : ℝ) / 80 = 2 * ((u : ℝ) / 2 + 20))
    (hl : (l : ℝ) / 80 = (2 - 1 / 2) * ((u : ℝ) / 2 + 20)) (hkp : 0 < middleTailExpDen k)
    (hlp : 0 < middleTailExpDen l) :
    (endpointValue u j k l : ℝ) ≤
      gaussianMidResidual (7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale) 0 (61 / 1000)
        (middleResidualRates 2)
        (middleRatProfiles 2 (7 / 2) (middleK141Scale : ℝ) (middleK141Profile.map (Rat.castHom ℝ))
          ((middleMomentPoly middleK141Profile (5 / 2) 0).map (Rat.castHom ℝ)))
        ((u : ℝ) / 2 + 20) :=
  endpoint_le_at u 2 j k l (by decide) hj hk hl hkp hlp

/-- The three outward K141 endpoint comparisons have a common lower bound. -/
private theorem endpoint_checks :
    (-18 : ℚ) ≤ endpointValue 0 800 3200 2400 ∧
      (-18 : ℚ) ≤ endpointValue 5 900 3600 2700 ∧ (-18 : ℚ) ≤ endpointValue 10 1000 4000 3000 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The K141 residual is at least minus eighteen at all three cell endpoints. -/
public theorem middle_k141_residual_endpoints :
    let F :=
      gaussianMidResidual (7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale) 0 (61 / 1000)
        (middleResidualRates 2)
        (middleRatProfiles 2 (7 / 2) (middleK141Scale : ℝ) (middleK141Profile.map (Rat.castHom ℝ))
          ((middleMomentPoly middleK141Profile (5 / 2) 0).map (Rat.castHom ℝ)))
    (-18 : ℝ) ≤ F 20 ∧ (-18 : ℝ) ≤ F (45 / 2) ∧ (-18 : ℝ) ≤ F 25 := by
  intro F
  have h₀ :=
    endpoint_le 0 800 3200 2400 (by norm_num only) (by norm_num only) (by norm_num only)
      (by decide +kernel) (by decide +kernel)
  have h₁ :=
    endpoint_le 5 900 3600 2700 (by norm_num only) (by norm_num only) (by norm_num only)
      (by decide +kernel) (by decide +kernel)
  have h₂ :=
    endpoint_le 10 1000 4000 3000 (by norm_num only) (by norm_num only) (by norm_num only)
      (by decide +kernel) (by decide +kernel)
  have hc₀ := (Rat.cast_le (K := ℝ)).mpr endpoint_checks.1
  have hc₁ := (Rat.cast_le (K := ℝ)).mpr endpoint_checks.2.1
  have hc₂ := (Rat.cast_le (K := ℝ)).mpr endpoint_checks.2.2
  norm_num only [Rat.cast_neg, Rat.cast_ofNat, Int.cast_ofNat,
    Int.cast_zero] at hc₀ hc₁ hc₂ h₀ h₁ h₂
  dsimp only [F]
  norm_num only
  exact ⟨hc₀.trans h₀, hc₁.trans h₁, hc₂.trans h₂⟩

/-- The K141 rational decay profiles used in its derivative checks. -/
private noncomputable def k141Profiles : Fin 2 → Polynomial ℝ :=
  middleRatProfiles 2 (7 / 2) (middleK141Scale : ℝ) (middleK141Profile.map (Rat.castHom ℝ))
    ((middleMomentPoly middleK141Profile (5 / 2) 0).map (Rat.castHom ℝ))

/-- Total curvature cap at the right local offset, using the left grid indices. -/
private def curvatureValue (u : ℤ) (j k : ℕ) : ℚ :=
  middleCurvUpper costRows.1 31 4 2 u 2 / middleTailExpDen j +
    middleCurvUpper costRows.2 31 3 2 u 2 / middleTailExpDen k

/-- Transfer the K141 integer comparisons to the signed residual curvature. -/
private theorem curvature_le {x l : ℝ} (u : ℤ) (j k : ℕ) (hu : 0 ≤ u) (hx : 20 ≤ x) (hl : l ≤ x)
    (hxu : x - 20 ≤ (u : ℝ) / 2) (hj : (j : ℝ) / 80 = 2 * l) (hk : (k : ℝ) / 80 = (3 / 2) * l)
    (hjp : 0 < middleTailExpDen j) (hkp : 0 < middleTailExpDen k) :
    gaussianMidResidualCurv (7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale) (61 / 1000)
        (middleResidualRates 2) k141Profiles x ≤
      (curvatureValue u j k : ℝ) := by
  have hrow (t : ℝ) :=
    middle_input_rows_eval BData 31 20 5 3 2 middleK141Scale (by decide) (by decide) (by decide)
      (by decide) t
  norm_num only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] at hrow
  have hrow₀ (t : ℝ) :
    ((costRows.1.poly 31).map (Rat.castHom ℝ)).eval t = (k141Profiles 0).eval (t + 20) := by
    simpa only [k141Profiles, middleK141Profile, costRows] using (hrow t).1
  have hrow₁ (t : ℝ) :
    ((costRows.2.poly 31).map (Rat.castHom ℝ)).eval t = (k141Profiles 1).eval (t + 20) := by
    simpa only [k141Profiles, middleK141Profile, costRows] using (hrow t).2
  have hl' : l ≤ x - 20 + 20 := by rwa [sub_add_cancel]
  have ht := sub_nonneg.mpr hx
  have h₀ :=
    middle_row_decay_curv_le costRows.1 31 4 2 u 2 j cost_rows_pos.1 (by decide) (by decide) hu
      (by decide) ht hxu hl'
      (by simpa only [Int.cast_ofNat, show (4 / 2 : ℝ) = 2 by norm_num only] using hj) hjp hrow₀
  have h₁ :=
    middle_row_decay_curv_le costRows.2 31 3 2 u 2 k cost_rows_pos.2 (by decide) (by decide) hu
      (by decide) ht hxu hl' (by simpa only [Int.cast_ofNat] using hk) hkp hrow₁
  have h :=
    gaussian_mid_curv_le_decay
      (show 7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale ≤ 0 by
        norm_num only [gaussianDirectScale])
      (by norm_num only : (0 : ℝ) ≤ 61 / 1000) (middleResidualRates 2) k141Profiles x
  have er : middleResidualRates 2 1 = (3 / 2 : ℝ) := by
    change 2 - 1 / 2 = (3 / 2 : ℝ)
    norm_num only
  rw [gaussianDecaySum, Fin.sum_univ_two, er] at h
  simp only [middleResidualRates, Fin.cases_zero] at h
  simp only [sub_add_cancel, Int.cast_ofNat, show (4 / 2 : ℝ) = 2 by norm_num only] at h₀ h₁
  rw [curvatureValue, Rat.cast_add]
  linarith only [h, h₀, h₁]

/-- The two K141 cells each have signed curvature at most two. -/
private theorem curvature_checks :
    curvatureValue 5 3200 2400 ≤ 2 ∧ curvatureValue 10 3600 2700 ≤ 2 := by
  constructor <;> decide +kernel

/-- The tighter rational endpoint bounds and the first curvature bound
give a residual of at least minus 133/8 throughout the first K141 cell. -/
private theorem k141_first_residual_ge {x : ℝ} (hx : x ∈ Set.Icc (20 : ℝ) (45 / 2)) :
    -133 / 8 ≤
      gaussianMidResidual (7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale) 0 (61 / 1000)
        (middleResidualRates 2) k141Profiles x := by
  let s : ℝ := 7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale
  let f := gaussianMidResidual s 0 (61 / 1000) (middleResidualRates 2) k141Profiles
  have hf := gaussian_mid_residual_deriv s 0 (61 / 1000) (middleResidualRates 2) k141Profiles
  have hg := gaussian_mid_residual_curv s (61 / 1000) (middleResidualRates 2) k141Profiles
  have h₀ :=
    endpoint_le 0 800 3200 2400 (by norm_num only) (by norm_num only) (by norm_num only)
      (by decide +kernel) (by decide +kernel)
  have h₁ :=
    endpoint_le 5 900 3600 2700 (by norm_num only) (by norm_num only) (by norm_num only)
      (by decide +kernel) (by decide +kernel)
  have h₀' :=
    (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : (-15 : ℚ) ≤ endpointValue 0 800 3200 2400)
  have h₁' :=
    (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : (-15 : ℚ) ≤ endpointValue 5 900 3600 2700)
  have hleft : -15 ≤ f 20 := by
    dsimp only [f, s, k141Profiles]
    norm_num only [Rat.cast_neg, Rat.cast_ofNat, Int.cast_zero, zero_div, zero_add] at h₀ h₀' ⊢
    exact h₀'.trans h₀
  have hright : -15 ≤ f (45 / 2) := by
    dsimp only [f, s, k141Profiles]
    norm_num only [Rat.cast_neg, Rat.cast_ofNat, Int.cast_ofNat] at h₁ h₁' ⊢
    exact h₁'.trans h₁
  have hcurv (t : ℝ) (ht : t ∈ Set.Ioo (20 : ℝ) (45 / 2)) := by
    have hb₀ : (curvatureValue 5 3200 2400 : ℝ) ≤ 2 := by exact_mod_cast curvature_checks.1
    exact
      (curvature_le 5 3200 2400 (by decide) ht.1.le ht.1.le
            (by
              norm_num only [Int.cast_ofNat]; linarith only [ht.2])
            (by norm_num only) (by norm_num only) (by decide +kernel) (by decide +kernel)).trans
        hb₀
  have he :=
    Analysis.cell_lower_of_curvature hx (by norm_num only : (0 : ℝ) ≤ 2)
      (fun t _ ↦ (hf t).continuousAt.continuousWithinAt) (fun t _ ↦ hf t) (fun t _ ↦ hg t) hcurv
      hleft hright
  change -133 / 8 ≤ f x
  linarith only [he]

/-- Resolve the transition across the K141 cells using half-unit intervals.
Their endpoint residuals exceed minus 151/10, and the curvature loss is at most 1/16. -/
private theorem k141_transition_residual_ge {x : ℝ} (hx : x ∈ Set.Icc (22 : ℝ) 23) :
    -76 / 5 ≤
      gaussianMidResidual (7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale) 0 (61 / 1000)
        (middleResidualRates 2) k141Profiles x := by
  let s : ℝ := 7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale
  let f := gaussianMidResidual s 0 (61 / 1000) (middleResidualRates 2) k141Profiles
  have hf := gaussian_mid_residual_deriv s 0 (61 / 1000) (middleResidualRates 2) k141Profiles
  have hg := gaussian_mid_residual_curv s (61 / 1000) (middleResidualRates 2) k141Profiles
  have hc {l r : ℝ} : ContinuousOn f (Set.Icc l r) := fun t _ ↦
    (hf t).continuousAt.continuousWithinAt
  have h₀ :=
    endpoint_le 4 880 3520 2640 (by norm_num only) (by norm_num only) (by norm_num only)
      (by decide +kernel) (by decide +kernel)
  have h₁ :=
    endpoint_le 5 900 3600 2700 (by norm_num only) (by norm_num only) (by norm_num only)
      (by decide +kernel) (by decide +kernel)
  have h₂ :=
    endpoint_le 6 920 3680 2760 (by norm_num only) (by norm_num only) (by norm_num only)
      (by decide +kernel) (by decide +kernel)
  have h₀' :=
    (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : (-151 / 10 : ℚ) ≤ endpointValue 4 880 3520 2640)
  have h₁' :=
    (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : (-151 / 10 : ℚ) ≤ endpointValue 5 900 3600 2700)
  have h₂' :=
    (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : (-151 / 10 : ℚ) ≤ endpointValue 6 920 3680 2760)
  have hh₀ : -151 / 10 ≤ f 22 := by
    dsimp only [f, s, k141Profiles]
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Int.cast_ofNat] at h₀ h₀' ⊢
    exact h₀'.trans h₀
  have hh₁ : -151 / 10 ≤ f (45 / 2) := by
    dsimp only [f, s, k141Profiles]
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Int.cast_ofNat] at h₁ h₁' ⊢
    exact h₁'.trans h₁
  have hh₂ : -151 / 10 ≤ f 23 := by
    dsimp only [f, s, k141Profiles]
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Int.cast_ofNat] at h₂ h₂' ⊢
    exact h₂'.trans h₂
  change -76 / 5 ≤ f x
  by_cases h : x ≤ 45 / 2
  · have hcurv (t : ℝ) (ht : t ∈ Set.Ioo (22 : ℝ) (45 / 2)) := by
      have hb : (curvatureValue 5 3200 2400 : ℝ) ≤ 2 := by exact_mod_cast curvature_checks.1
      have ht₀ : 20 ≤ t := by linarith only [ht.1]
      exact
        (curvature_le 5 3200 2400 (by decide) ht₀ ht₀
              (by
                norm_num only [Int.cast_ofNat]; linarith only [ht.2])
              (by norm_num only) (by norm_num only) (by decide +kernel) (by decide +kernel)).trans
          hb
    have he :=
      Analysis.cell_lower_of_curvature ⟨hx.1, h⟩ (by norm_num only : (0 : ℝ) ≤ 2) hc
        (fun t _ ↦ hf t) (fun t _ ↦ hg t) hcurv hh₀ hh₁
    linarith only [he]
  · have hcurv (t : ℝ) (ht : t ∈ Set.Ioo (45 / 2 : ℝ) 23) := by
      have hb : (curvatureValue 10 3600 2700 : ℝ) ≤ 2 := by exact_mod_cast curvature_checks.2
      have ht₀ : 20 ≤ t := by linarith only [ht.1]
      exact
        (curvature_le 10 3600 2700 (by decide) ht₀ ht.1.le
              (by
                norm_num only [Int.cast_ofNat]; linarith only [ht.2])
              (by norm_num only) (by norm_num only) (by decide +kernel) (by decide +kernel)).trans
          hb
    have he :=
      Analysis.cell_lower_of_curvature ⟨(lt_of_not_ge h).le, hx.2⟩ (by norm_num only : (0 : ℝ) ≤ 2)
        hc (fun t _ ↦ hf t) (fun t _ ↦ hg t) hcurv hh₁ hh₂
    linarith only [he]

/-- Bound the residual on the short cell from 23 to 461/20. -/
private theorem k141_short_residual_ge {x : ℝ} (hx : x ∈ Set.Icc (23 : ℝ) (461 / 20)) :
    -1511 / 100 ≤
      gaussianMidResidual (7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale) 0 (61 / 1000)
        (middleResidualRates 2) k141Profiles x := by
  let s : ℝ := 7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale
  let f := gaussianMidResidual s 0 (61 / 1000) (middleResidualRates 2) k141Profiles
  have hf := gaussian_mid_residual_deriv s 0 (61 / 1000) (middleResidualRates 2) k141Profiles
  have hg := gaussian_mid_residual_curv s (61 / 1000) (middleResidualRates 2) k141Profiles
  have hc : ContinuousOn f (Set.Icc (23 : ℝ) (461 / 20)) := fun t _ ↦
    (hf t).continuousAt.continuousWithinAt
  have hleft :=
    endpoint_le 6 920 3680 2760 (by norm_num only) (by norm_num only) (by norm_num only)
      (by decide +kernel) (by decide +kernel)
  have hright :=
    endpoint_le_at 122 40 922 3688 2766 (by decide) (by norm_num only) (by norm_num only)
      (by norm_num only) (by decide +kernel) (by decide +kernel)
  have hl :=
    (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : (-151 / 10 : ℚ) ≤ endpointValue 6 920 3680 2760)
  have hr :=
    (Rat.cast_le (K := ℝ)).mpr
      (by decide +kernel : (-151 / 10 : ℚ) ≤ endpointValueAt 122 40 922 3688 2766)
  have hl' : -151 / 10 ≤ f 23 := by
    dsimp only [f, s, k141Profiles]
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Int.cast_ofNat] at hl hleft ⊢
    exact hl.trans hleft
  have hr' : -151 / 10 ≤ f (461 / 20) := by
    dsimp only [f, s, k141Profiles]
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Int.cast_ofNat,
      Nat.cast_ofNat] at hr hright ⊢
    exact hr.trans hright
  have hcurv (t : ℝ) (ht : t ∈ Set.Ioo (23 : ℝ) (461 / 20)) := by
    have hk : (curvatureValue 7 3680 2760 : ℝ) ≤ 2 := by
      exact_mod_cast (show curvatureValue 7 3680 2760 ≤ 2 by decide +kernel)
    exact
      (curvature_le 7 3680 2760 (by decide) (by linarith only [ht.1]) ht.1.le
            (by
              norm_num only [Int.cast_ofNat]; linarith only [ht.2])
            (by norm_num only) (by norm_num only) (by decide +kernel) (by decide +kernel)).trans
        hk
  have he :=
    Analysis.cell_lower_of_curvature hx (by norm_num only : (0 : ℝ) ≤ 2) hc (fun t _ ↦ hf t)
      (fun t _ ↦ hg t) hcurv hl' hr'
  change -1511 / 100 ≤ f x
  linarith only [he]

/-- Bound the residual on the extended cell from 23 to 929/40. -/
private theorem k141_final_residual_ge {x : ℝ} (hx : x ∈ Set.Icc (23 : ℝ) (929 / 40)) :
    -383 / 25 ≤
      gaussianMidResidual (7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale) 0 (61 / 1000)
        (middleResidualRates 2) k141Profiles x := by
  let s : ℝ := 7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale
  let f := gaussianMidResidual s 0 (61 / 1000) (middleResidualRates 2) k141Profiles
  have hf := gaussian_mid_residual_deriv s 0 (61 / 1000) (middleResidualRates 2) k141Profiles
  have hg := gaussian_mid_residual_curv s (61 / 1000) (middleResidualRates 2) k141Profiles
  have hc : ContinuousOn f (Set.Icc (23 : ℝ) (929 / 40)) := fun t _ ↦
    (hf t).continuousAt.continuousWithinAt
  have hleft :=
    endpoint_le 6 920 3680 2760 (by norm_num only) (by norm_num only) (by norm_num only)
      (by decide +kernel) (by decide +kernel)
  have hright :=
    endpoint_le_at 129 40 929 3716 2787 (by decide) (by norm_num only) (by norm_num only)
      (by norm_num only) (by decide +kernel) (by decide +kernel)
  have hl :=
    (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : (-153 / 10 : ℚ) ≤ endpointValue 6 920 3680 2760)
  have hr :=
    (Rat.cast_le (K := ℝ)).mpr
      (by decide +kernel : (-153 / 10 : ℚ) ≤ endpointValueAt 129 40 929 3716 2787)
  have hl' : -153 / 10 ≤ f 23 := by
    dsimp only [f, s, k141Profiles]
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Int.cast_ofNat] at hl hleft ⊢
    exact hl.trans hleft
  have hr' : -153 / 10 ≤ f (929 / 40) := by
    dsimp only [f, s, k141Profiles]
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Int.cast_ofNat,
      Nat.cast_ofNat] at hr hright ⊢
    exact hr.trans hright
  have hcurv (t : ℝ) (ht : t ∈ Set.Ioo (23 : ℝ) (929 / 40)) := by
    have hk : (curvatureValue 7 3680 2760 : ℝ) ≤ 2 := by
      exact_mod_cast (show curvatureValue 7 3680 2760 ≤ 2 by decide +kernel)
    exact
      (curvature_le 7 3680 2760 (by decide) (by linarith only [ht.1]) ht.1.le
            (by
              norm_num only [Int.cast_ofNat]; linarith only [ht.2])
            (by norm_num only) (by norm_num only) (by decide +kernel) (by decide +kernel)).trans
        hk
  have he :=
    Analysis.cell_lower_of_curvature hx (by norm_num only : (0 : ℝ) ≤ 2) hc (fun t _ ↦ hf t)
      (fun t _ ↦ hg t) hcurv hl' hr'
  change -383 / 25 ≤ f x
  linarith only [he]

/-- Bound the residual on the extended cell from 23 to 467/20. -/
private theorem k141_gamma_residual_ge {x : ℝ} (hx : x ∈ Set.Icc (23 : ℝ) (935 / 40)) :
    -1917 / 125 ≤
      gaussianMidResidual (7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale) 0 (61 / 1000)
        (middleResidualRates 2) k141Profiles x := by
  let s : ℝ := 7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale
  let f := gaussianMidResidual s 0 (61 / 1000) (middleResidualRates 2) k141Profiles
  have hf := gaussian_mid_residual_deriv s 0 (61 / 1000) (middleResidualRates 2) k141Profiles
  have hg := gaussian_mid_residual_curv s (61 / 1000) (middleResidualRates 2) k141Profiles
  have hc : ContinuousOn f (Set.Icc (23 : ℝ) (935 / 40)) := fun t _ ↦
    (hf t).continuousAt.continuousWithinAt
  have hleft :=
    endpoint_le 6 920 3680 2760 (by norm_num only) (by norm_num only) (by norm_num only)
      (by decide +kernel) (by decide +kernel)
  have hright :=
    endpoint_le_at 135 40 935 3740 2805 (by decide) (by norm_num only) (by norm_num only)
      (by norm_num only) (by decide +kernel) (by decide +kernel)
  have hl :=
    (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : (-153 / 10 : ℚ) ≤ endpointValue 6 920 3680 2760)
  have hr :=
    (Rat.cast_le (K := ℝ)).mpr
      (by decide +kernel : (-153 / 10 : ℚ) ≤ endpointValueAt 135 40 935 3740 2805)
  have hl' : -153 / 10 ≤ f 23 := by
    dsimp only [f, s, k141Profiles]
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Int.cast_ofNat] at hl hleft ⊢
    exact hl.trans hleft
  have hr' : -153 / 10 ≤ f (935 / 40) := by
    dsimp only [f, s, k141Profiles]
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Int.cast_ofNat,
      Nat.cast_ofNat] at hr hright ⊢
    exact hr.trans hright
  have hcurv (t : ℝ) (ht : t ∈ Set.Ioo (23 : ℝ) (935 / 40)) := by
    have hk : (curvatureValue 7 3680 2760 : ℝ) ≤ 2 := by
      exact_mod_cast (show curvatureValue 7 3680 2760 ≤ 2 by decide +kernel)
    exact
      (curvature_le 7 3680 2760 (by decide) (by linarith only [ht.1]) ht.1.le
            (by
              norm_num only [Int.cast_ofNat]; linarith only [ht.2])
            (by norm_num only) (by norm_num only) (by decide +kernel) (by decide +kernel)).trans
        hk
  have he :=
    Analysis.cell_lower_of_curvature hx (by norm_num only : (0 : ℝ) ≤ 2) hc (fun t _ ↦ hf t)
      (fun t _ ↦ hg t) hcurv hl' hr'
  change -1917 / 125 ≤ f x
  linarith only [he]

/-- Certify the short K141 cell above 467/20 by its two rational endpoint values. -/
private theorem k141_last_residual_ge {x : ℝ} (hx : x ∈ Set.Icc (467 / 20 : ℝ) (47 / 2)) :
    -7703 / 500 ≤
      gaussianMidResidual (7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale) 0 (61 / 1000)
        (middleResidualRates 2) k141Profiles x := by
  let s : ℝ := 7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale
  let f := gaussianMidResidual s 0 (61 / 1000) (middleResidualRates 2) k141Profiles
  have hf := gaussian_mid_residual_deriv s 0 (61 / 1000) (middleResidualRates 2) k141Profiles
  have hg := gaussian_mid_residual_curv s (61 / 1000) (middleResidualRates 2) k141Profiles
  have hc : ContinuousOn f (Set.Icc (467 / 20 : ℝ) (47 / 2)) := fun t _ ↦
    (hf t).continuousAt.continuousWithinAt
  have hleft :=
    endpoint_le_at 134 40 934 3736 2802 (by decide) (by norm_num only) (by norm_num only)
      (by norm_num only) (by decide +kernel) (by decide +kernel)
  have hright :=
    endpoint_le_at 140 40 940 3760 2820 (by decide) (by norm_num only) (by norm_num only)
      (by norm_num only) (by decide +kernel) (by decide +kernel)
  have hl :=
    (Rat.cast_le (K := ℝ)).mpr
      (by decide +kernel : (-154 / 10 : ℚ) ≤ endpointValueAt 134 40 934 3736 2802)
  have hr :=
    (Rat.cast_le (K := ℝ)).mpr
      (by decide +kernel : (-154 / 10 : ℚ) ≤ endpointValueAt 140 40 940 3760 2820)
  have hl' : -154 / 10 ≤ f (467 / 20) := by
    dsimp only [f, s, k141Profiles]
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Int.cast_ofNat,
      Nat.cast_ofNat] at hl hleft ⊢
    exact hl.trans hleft
  have hr' : -154 / 10 ≤ f (47 / 2) := by
    dsimp only [f, s, k141Profiles]
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Int.cast_ofNat,
      Nat.cast_ofNat] at hr hright ⊢
    exact hr.trans hright
  have hcurv (t : ℝ) (ht : t ∈ Set.Ioo (467 / 20 : ℝ) (47 / 2)) := by
    have hk : (curvatureValue 7 3680 2760 : ℝ) ≤ 2 := by
      exact_mod_cast (show curvatureValue 7 3680 2760 ≤ 2 by decide +kernel)
    exact
      (curvature_le (x := t) (l := 23) 7 3680 2760 (by decide) (by linarith only [ht.1])
            (by linarith only [ht.1])
            (by
              norm_num only [Int.cast_ofNat]; linarith only [ht.2])
            (by norm_num only) (by norm_num only) (by decide +kernel) (by decide +kernel)).trans
        hk
  have he :=
    Analysis.cell_lower_of_curvature hx (by norm_num only : (0 : ℝ) ≤ 2) hc (fun t _ ↦ hf t)
      (fun t _ ↦ hg t) hcurv hl' hr'
  change -7703 / 500 ≤ f x
  linarith only [he]

/-- Join the short cell to the earlier K141 transition. -/
private theorem k141_extended_residual_ge {x : ℝ} (hx : x ∈ Set.Icc (22 : ℝ) (921 / 40)) :
    -76 / 5 ≤
      gaussianMidResidual (7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale) 0 (61 / 1000)
        (middleResidualRates 2) k141Profiles x := by
  by_cases h : x ≤ 23
  · exact k141_transition_residual_ge ⟨hx.1, h⟩
  exact
    (by norm_num only : (-76 / 5 : ℝ) ≤ -1511 / 100).trans
      (k141_short_residual_ge ⟨(lt_of_not_ge h).le, hx.2.trans (by norm_num only)⟩)

/-- Both K141 cells have residual at least minus twenty, with their common
endpoint lower bound and a curvature loss of at most (25/16). -/
public theorem middle_k141_residual_ge {x : ℝ} (hx : x ∈ Set.Icc (20 : ℝ) 25) :
    -20 ≤
      gaussianMidResidual (7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale) 0 (61 / 1000)
        (middleResidualRates 2)
        (middleRatProfiles 2 (7 / 2) (middleK141Scale : ℝ) (middleK141Profile.map (Rat.castHom ℝ))
          ((middleMomentPoly middleK141Profile (5 / 2) 0).map (Rat.castHom ℝ)))
        x := by
  let s : ℝ := 7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale
  let f := gaussianMidResidual s 0 (61 / 1000) (middleResidualRates 2) k141Profiles
  have hf := gaussian_mid_residual_deriv s 0 (61 / 1000) (middleResidualRates 2) k141Profiles
  have hg := gaussian_mid_residual_curv s (61 / 1000) (middleResidualRates 2) k141Profiles
  have hc {l r : ℝ} : ContinuousOn f (Set.Icc l r) := fun t _ ↦
    (hf t).continuousAt.continuousWithinAt
  obtain ⟨_, h₁, h₂⟩ := middle_k141_residual_endpoints
  have hb₁ : (curvatureValue 10 3600 2700 : ℝ) ≤ 2 := by exact_mod_cast curvature_checks.2
  change -20 ≤ f x
  by_cases h : x ≤ 45 / 2
  · exact (by norm_num only : (-20 : ℝ) ≤ -133 / 8).trans (k141_first_residual_ge ⟨hx.1, h⟩)
  · have hcurv (t : ℝ) (ht : t ∈ Set.Ioo (45 / 2 : ℝ) 25) := by
      exact
        (curvature_le 10 3600 2700 (by decide)
              ((by norm_num only : (20 : ℝ) ≤ 45 / 2).trans ht.1.le) ht.1.le
              (by
                norm_num only [Int.cast_ofNat]; linarith only [ht.2])
              (by norm_num only) (by norm_num only) (by decide +kernel) (by decide +kernel)).trans
          hb₁
    have he :=
      Analysis.cell_lower_of_curvature ⟨le_of_not_ge h, hx.2⟩ (by norm_num only : (0 : ℝ) ≤ 2) hc
        (fun t _ ↦ hf t) (fun t _ ↦ hg t) hcurv h₁ h₂
    linarith only [he]

/-- A uniform Korselt triple in the K141 logarithmic input interval has a
rejecting prime at most the squared direct cutoff under GRH. -/
public theorem middle_k141_direct_witness
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : Real.log n ∈ Set.Icc (42410 : ℝ) 400000) :
    ∃ l : ℕ,
      l.Prime ∧
        (l : ℝ) ≤ (gaussianDirectScale * Real.log n) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
  classical
  by_contra h
  have hpass (l : ℕ) (hl : l.Prime) (hb : (l : ℝ) ≤ (gaussianDirectScale * Real.log n) ^ 2) :
    PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
    by_contra hfail
    exact h ⟨l, hl, hb, hfail⟩
  have hlo := middle_k141_residual_ge (gaussian_k141_log_range hL)
  have hup := middle_k141_rat_ceiling hGRH hn ho hu hprod hp hq hr hL hpass
  linarith only [hlo, hup]

/-- Above twenty, an upper endpoint bounds the increasing K141 profile. -/
private theorem k141_profile_mono :
    MonotoneOn (middleK141Profile.map (Rat.castHom ℝ)).eval (Set.Ici 20) := by
  let B := middleK141Profile.map (Rat.castHom ℝ)
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact B.continuous.continuousOn
  · exact B.differentiable.differentiableOn
  · intro z hz
    rw [Polynomial.deriv]
    exact middle_k141_tail_sign 1 (interior_subset hz)

/-- Bound the reflected charge on one cell by evaluating its increasing polynomial at the
right endpoint and its decreasing exponential factor at the left endpoint. -/
private theorem k141_reflected_cell {z : ℝ} {lo hi V W : ℚ} (hz : 20 ≤ z) (hl : (lo : ℝ) ≤ z)
    (hh : z ≤ (hi : ℝ)) (hlo : 0 ≤ lo) (hV : 0 < V) (hexp : V ≤ middleExpSum (lo / 2) 40)
    (hpoly : middleK141Profile.eval hi ≤ W) (hcost : (7 / 1000 : ℚ) * W / V ^ 4 ≤ 3 / 12500) :
    (middleK141Norm : ℝ) * Real.exp (-2 * z) * (middleK141Profile.map (Rat.castHom ℝ)).eval z ≤
      3 / 12500 := by
  have hcast := (Rat.cast_le (K := ℝ)).mpr hpoly
  change (Rat.castHom ℝ) (middleK141Profile.eval hi) ≤ _ at hcast
  rw [← Polynomial.eval_map_apply] at hcast
  have hB := (k141_profile_mono hz (hz.trans hh) hh).trans hcast
  have hV₀ : 0 < (V : ℝ) := Rat.cast_pos.mpr hV
  have he₁ : (V : ℝ) ≤ Real.exp ((lo : ℝ) / 2) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (middle_le_exp (x := lo / 2) (V := V) (div_nonneg hlo (by norm_num only)) hexp)
  have he₄ : (V : ℝ) ^ 4 ≤ Real.exp (2 * z) := by
    calc
      _ ≤ Real.exp ((lo : ℝ) / 2) ^ 4 := pow_le_pow_left₀ hV₀.le he₁ 4
      _ = Real.exp (2 * (lo : ℝ)) := by
        rw [← Real.exp_natCast_mul]; congr 1; norm_num only [Nat.cast_ofNat]; ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (by norm_num only))
  have he : Real.exp (-2 * z) ≤ 1 / (V : ℝ) ^ 4 := by
    rw [show -2 * z = -(2 * z) by ring, Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (pow_pos hV₀ 4)).mpr he₄
  have hk : (middleK141Norm : ℝ) ≤ 7 / 1000 := by
    norm_num only [middleK141Norm, Rat.cast_div, Rat.cast_ofNat]
  have hκ : (0 : ℝ) ≤ middleK141Norm := Rat.cast_nonneg.mpr (by decide +kernel)
  have hw := mul_le_mul hk he (Real.exp_nonneg _) (by norm_num only)
  calc
    _ ≤ (7 / 1000 : ℝ) * (1 / (V : ℝ) ^ 4) * (W : ℝ) :=
      mul_le_mul hw hB (middle_k141_tail_sign 0 hz) (by positivity)
    _ = (7 / 1000 : ℝ) * (W : ℝ) / (V : ℝ) ^ 4 := by ring
    _ ≤ _ := by
      simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hcost

/-- Rational upper bounds for the profile at the five right endpoints. -/
private theorem k141_reflected_endpoints :
    middleK141Profile.eval 24 ≤ 8490000000000000000 ∧
      middleK141Profile.eval (49 / 2) ≤ 17060000000000000000 ∧
      middleK141Profile.eval 25 ≤ 34160000000000000000 ∧
      middleK141Profile.eval (51 / 2) ≤ 68130000000000000000 ∧
      middleK141Profile.eval 26 ≤ 135290000000000000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [Polynomial.eval_eq_sum_range' (n := 32) (Nat.lt_succ_of_le middle_k141_comp_profile.1),
      middleK141Profile] <;>
    simp only [BData.poly_coeff_all 31 (by decide +kernel)] <;>
    decide +kernel

/-- Five half-unit cells yield a common bound for the first K141 reflected charge. -/
private theorem k141_reflected_shift_bound {x : ℝ} (hl : 20 ≤ x) (hh : x ≤ 45 / 2) :
    (middleK141Norm : ℝ) * Real.exp (-2 * (x + 7 / 2)) *
        (middleK141Profile.map (Rat.castHom ℝ)).eval (x + 7 / 2) ≤
      3 / 12500 := by
  let z := x + 7 / 2
  have hz : 20 ≤ z := by
    dsimp only [z]; linarith only [hl]
  have h₀ : 47 / 2 ≤ z := by
    dsimp only [z]; linarith only [hl]
  have h₅ : z ≤ 26 := by
    dsimp only [z]; linarith only [hh]
  change
    (middleK141Norm : ℝ) * Real.exp (-2 * z) * (middleK141Profile.map (Rat.castHom ℝ)).eval z ≤
      3 / 12500
  obtain ⟨hp₁, hp₂, hp₃, hp₄, hp₅⟩ := k141_reflected_endpoints
  rcases le_or_gt z 24 with h₁ | h₁
  · refine
      k141_reflected_cell (lo := 47 / 2) (hi := 24) (V := 126700) (W := 8490000000000000000) hz ?_
        ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) hp₁ (by decide +kernel)
    · simpa only [Rat.cast_div, Rat.cast_ofNat] using h₀
    · simpa only [Rat.cast_ofNat] using h₁
  · rcases le_or_gt z (49 / 2) with h₂ | h₂
    · refine
        k141_reflected_cell (lo := 24) (hi := 49 / 2) (V := 162700) (W := 17060000000000000000) hz
          ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) hp₂ (by decide +kernel)
      · simpa only [Rat.cast_ofNat] using h₁.le
      · simpa only [Rat.cast_div, Rat.cast_ofNat] using h₂
    · rcases le_or_gt z 25 with h₃ | h₃
      · refine
          k141_reflected_cell (lo := 49 / 2) (hi := 25) (V := 208900) (W := 34160000000000000000) hz
            ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) hp₃
            (by decide +kernel)
        · simpa only [Rat.cast_div, Rat.cast_ofNat] using h₂.le
        · simpa only [Rat.cast_ofNat] using h₃
      · rcases le_or_gt z (51 / 2) with h₄ | h₄
        · refine
            k141_reflected_cell (lo := 25) (hi := 51 / 2) (V := 268300) (W := 68130000000000000000)
              hz ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) hp₄
              (by decide +kernel)
          · simpa only [Rat.cast_ofNat] using h₃.le
          · simpa only [Rat.cast_div, Rat.cast_ofNat] using h₄
        · refine
            k141_reflected_cell (lo := 51 / 2) (hi := 26) (V := 344500) (W := 135290000000000000000)
              hz ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) hp₅
              (by decide +kernel)
          · simpa only [Rat.cast_div, Rat.cast_ofNat] using h₄.le
          · simpa only [Rat.cast_ofNat] using h₅

/-- On the shortened K141 interval the coefficient of the reflected
conductor charge is small enough to translate the trial radius. -/
private theorem k141_reflected_transition_bound {x : ℝ} (hl : 22 ≤ x) (hh : x ≤ 935 / 40) :
    (middleK141Norm : ℝ) * Real.exp (-2 * (x + 7 / 2)) *
        (middleK141Profile.map (Rat.castHom ℝ)).eval (x + 7 / 2) ≤
      1 / 1000 := by
  let B := middleK141Profile.map (Rat.castHom ℝ)
  have hupper : middleK141Profile.eval 27 ≤ (1000000000000000000000 : ℚ) := by
    rw [Polynomial.eval_eq_sum_range' (n := 32) (Nat.lt_succ_of_le middle_k141_comp_profile.1),
      middleK141Profile]
    simp only [BData.poly_coeff_all 31 (by decide +kernel)]
    decide +kernel
  have hcast := (Rat.cast_le (K := ℝ)).mpr hupper
  change (Rat.castHom ℝ) (middleK141Profile.eval 27) ≤ _ at hcast
  rw [← Polynomial.eval_map_apply] at hcast
  norm_num only [Rat.coe_castHom, Rat.cast_div, Rat.cast_ofNat] at hcast
  have hB : B.eval (x + 7 / 2) ≤ 1000000000000000000000 :=
    (k141_profile_mono (by linarith only [hl] : 20 ≤ x + 7 / 2) (by norm_num only : (20 : ℝ) ≤ 27)
          (by linarith only [hh])).trans
      hcast
  have he : Real.exp (-2 * (x + 7 / 2)) ≤ 1 / 10 ^ 22 := by
    apply (Real.exp_le_exp.mpr (show -2 * (x + 7 / 2) ≤ -51 by linarith only [hl])).trans
    have h := middle_le_exp (x := 51 / 4) (V := 320000) (by decide +kernel) (by decide +kernel)
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
    have h51 : (10 : ℝ) ^ 22 ≤ Real.exp 51 := by
      calc
        _ ≤ (320000 : ℝ) ^ 4 := by norm_num only
        _ ≤ Real.exp (51 / 4) ^ 4 := pow_le_pow_left₀ (by norm_num only) h 4
        _ = _ := by
          rw [← Real.exp_natCast_mul]; norm_num only [Nat.cast_ofNat]
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num only)).mpr h51
  have hk : (middleK141Norm : ℝ) ≤ 7 / 1000 := by
    norm_num only [middleK141Norm, Rat.cast_div, Rat.cast_ofNat]
  have hκ : (0 : ℝ) ≤ middleK141Norm := Rat.cast_nonneg.mpr (by decide +kernel)
  have hw := mul_le_mul hk he (Real.exp_nonneg _) (by norm_num only)
  exact
    (mul_le_mul hw hB (middle_k141_tail_sign 0 (by linarith only [hl])) (by norm_num only)).trans
      (by norm_num only)

/-- The higher K141 cell has a smaller reflected conductor charge. -/
private theorem k141_reflected_last_bound {x : ℝ} (hl : 23 ≤ x) (hh : x ≤ 47 / 2) :
    (middleK141Norm : ℝ) * Real.exp (-2 * (x + 7 / 2)) *
        (middleK141Profile.map (Rat.castHom ℝ)).eval (x + 7 / 2) ≤
      7 / 100000 := by
  let B := middleK141Profile.map (Rat.castHom ℝ)
  have hupper : middleK141Profile.eval 27 ≤ (1000000000000000000000 : ℚ) := by
    rw [Polynomial.eval_eq_sum_range' (n := 32) (Nat.lt_succ_of_le middle_k141_comp_profile.1),
      middleK141Profile]
    simp only [BData.poly_coeff_all 31 (by decide +kernel)]
    decide +kernel
  have hcast := (Rat.cast_le (K := ℝ)).mpr hupper
  change (Rat.castHom ℝ) (middleK141Profile.eval 27) ≤ _ at hcast
  rw [← Polynomial.eval_map_apply] at hcast
  norm_num only [Rat.coe_castHom, Rat.cast_div, Rat.cast_ofNat] at hcast
  have hB : B.eval (x + 7 / 2) ≤ 1000000000000000000000 :=
    (k141_profile_mono (by linarith only [hl] : 20 ≤ x + 7 / 2) (by norm_num only : (20 : ℝ) ≤ 27)
          (by linarith only [hh])).trans
      hcast
  have he : Real.exp (-2 * (x + 7 / 2)) ≤ 1 / 10 ^ 23 := by
    apply (Real.exp_le_exp.mpr (show -2 * (x + 7 / 2) ≤ -53 by linarith only [hl])).trans
    have h := middle_le_exp (x := 53 / 4) (V := 565000) (by decide +kernel) (by decide +kernel)
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
    have h53 : (10 : ℝ) ^ 23 ≤ Real.exp 53 := by
      calc
        _ ≤ (565000 : ℝ) ^ 4 := by norm_num only
        _ ≤ Real.exp (53 / 4) ^ 4 := pow_le_pow_left₀ (by norm_num only) h 4
        _ = _ := by
          rw [← Real.exp_natCast_mul]; norm_num only [Nat.cast_ofNat]
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num only)).mpr h53
  have hk : (middleK141Norm : ℝ) ≤ 7 / 1000 := by
    norm_num only [middleK141Norm, Rat.cast_div, Rat.cast_ofNat]
  have hκ : (0 : ℝ) ≤ middleK141Norm := Rat.cast_nonneg.mpr (by decide +kernel)
  have hw := mul_le_mul hk he (Real.exp_nonneg _) (by norm_num only)
  exact
    (mul_le_mul hw hB (middle_k141_tail_sign 0 (by linarith only [hl])) (by norm_num only)).trans
      (by norm_num only)

/-- A common reflected conductor cap suffices for small translations on the
whole K141 interval. The unscaled profile is increasing up to the upper endpoint. -/
private theorem k141_reflected_full_bound {x : ℝ} (hl : 20 ≤ x) (hh : x ≤ 25) :
    (middleK141Norm : ℝ) * Real.exp (-2 * (x + 7 / 2)) *
        (middleK141Profile.map (Rat.castHom ℝ)).eval (x + 7 / 2) ≤
      1 := by
  let B := middleK141Profile.map (Rat.castHom ℝ)
  have h29 : middleK141Profile.eval 29 ≤ (10 : ℚ) ^ 22 := by
    rw [Polynomial.eval_eq_sum_range' (n := 32) (Nat.lt_succ_of_le middle_k141_comp_profile.1),
      middleK141Profile]
    simp only [BData.poly_coeff_all 31 (by decide +kernel)]
    decide +kernel
  have hcast := (Rat.cast_le (K := ℝ)).mpr h29
  change (Rat.castHom ℝ) (middleK141Profile.eval 29) ≤ _ at hcast
  rw [← Polynomial.eval_map_apply] at hcast
  norm_num only [Rat.coe_castHom, Rat.cast_pow, Rat.cast_ofNat] at hcast
  have hB : B.eval (x + 7 / 2) ≤ (10 : ℝ) ^ 22 :=
    (k141_profile_mono (by linarith only [hl] : 20 ≤ x + 7 / 2) (by norm_num only : (20 : ℝ) ≤ 29)
          (by linarith only [hh])).trans
      (by
        norm_num only; exact hcast)
  have he : Real.exp (-2 * (x + 7 / 2)) ≤ 1 / 10 ^ 20 := by
    apply (Real.exp_le_exp.mpr (show -2 * (x + 7 / 2) ≤ -47 by linarith only [hl])).trans
    have h := middle_le_exp (x := 47 / 4) (V := 100000) (by decide +kernel) (by decide +kernel)
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
    have h47 : (10 : ℝ) ^ 20 ≤ Real.exp 47 := by
      calc
        _ = (100000 : ℝ) ^ 4 := by norm_num only
        _ ≤ Real.exp (47 / 4) ^ 4 := pow_le_pow_left₀ (by norm_num only) h 4
        _ = _ := by
          rw [← Real.exp_natCast_mul]; norm_num only [Nat.cast_ofNat]
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num only)).mpr h47
  have hk : (middleK141Norm : ℝ) ≤ 7 / 1000 := by
    norm_num only [middleK141Norm, Rat.cast_div, Rat.cast_ofNat]
  have hw := mul_le_mul hk he (Real.exp_nonneg _) (by norm_num only)
  exact
    (mul_le_mul hw hB (middle_k141_tail_sign 0 (by linarith only [hl])) (by norm_num only)).trans
      (by norm_num only)

/-- Passage at a translated radius forces the K141 residual inequality
with the extra linear and reflected conductor costs. -/
private theorem k141_witness_of_shift_adaptive
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {δ t ε : ℝ} (hδ : 0 ≤ δ)
    (hL₀ : 0 < Real.log n - δ) (hlo : 20 ≤ Real.log ((gaussianDirectScale * (Real.log n - δ)) ^ 2))
    (hhi : Real.log ((gaussianDirectScale * (Real.log n - δ)) ^ 2) ≤ 25)
    (hres :
      t ≤
        gaussianMidResidual (7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale) 0 (61 / 1000)
          (middleResidualRates 2) k141Profiles
          (Real.log ((gaussianDirectScale * (Real.log n - δ)) ^ 2)))
    (hshift :
      let x := Real.log ((gaussianDirectScale * (Real.log n - δ)) ^ 2)
      (middleK141Norm : ℝ) * Real.exp (-2 * (x + 7 / 2)) *
          (middleK141Profile.map (Rat.castHom ℝ)).eval (x + 7 / 2) ≤
        ε)
    {g : ℝ}
    (hgain :
      let x := Real.log ((gaussianDirectScale * (Real.log n - δ)) ^ 2)
      g ≤ (61 / 1000 - k141BoundaryCost x) * (x / 2) ^ 2 + (1 / 10 - k141TailCap x))
    (hbudget :
      -(118 / 5 : ℝ) + (3 / 8 + 2 * ε) * δ <
        t + g +
          3 *
            (23 / 100 -
              k141GammaCap (Real.log ((gaussianDirectScale * (Real.log n - δ)) ^ 2) + 7 / 2))) :
    ∃ l : ℕ,
      l.Prime ∧
        (l : ℝ) ≤ (gaussianDirectScale * (Real.log n - δ)) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
  classical
  let L := Real.log n - δ
  let X := (gaussianDirectScale * L) ^ 2
  let x := Real.log X
  have hr₀ : 0 < gaussianDirectScale := by norm_num only [gaussianDirectScale]
  have hx := direct_middle_exp_half hL₀
  change Real.exp (x / 2) = gaussianDirectScale * L at hx
  change 20 ≤ x at hlo
  change x ≤ 25 at hhi
  change
    t ≤
      gaussianMidResidual (7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale) 0 (61 / 1000)
        (middleResidualRates 2) k141Profiles x at hres
  change
    (middleK141Norm : ℝ) * Real.exp (-2 * (x + 7 / 2)) *
        (middleK141Profile.map (Rat.castHom ℝ)).eval (x + 7 / 2) ≤
      ε at hshift
  by_contra h
  have hpass (l : ℕ) (hl : l.Prime) (hb : (l : ℝ) ≤ Real.exp x) :
    PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
    have hX : Real.exp x = X := Real.exp_log (pow_pos (mul_pos hr₀ hL₀) _)
    rw [hX] at hb
    exact Classical.byContradiction (fun hf ↦ h ⟨l, hl, hb, hf⟩)
  have hs := middle_k141_scalar_of_pass_adaptive hGRH hn ho hu hprod hp hq hr hlo hhi hpass
  let a : ℝ := 2
  let b : ℝ := 7 / 2
  let κ := (middleK141Norm : ℝ)
  let B := middleK141Profile.map (Rat.castHom ℝ)
  let M := (middleMomentPoly middleK141Profile (5 / 2) 0).map (Rat.castHom ℝ)
  let E := middleEulerDecay B (middleLowerEndpointPoly B M (a - 1 / 2)) κ a b (middleK141Scale : ℝ)
  let s := (7215924929 / 10 ^ 10 : ℝ) - 3 / 8 / gaussianDirectScale
  have hz : 20 ≤ x + b := by
    dsimp only [b]; linarith only [hlo]
  have hk : 0 ≤ κ := Rat.cast_nonneg.mpr (by decide +kernel)
  have hsc : κ * Real.exp (-a * b) ≤ (middleK141Scale : ℝ) := by
    norm_num only [a, b]
    exact middle_k141_scale_le
  have hM : 0 ≤ M.eval (x + b) :=
    middle_forward_moment_nonneg _ (5 / 2) _ (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (fun _ ht ↦ middle_k141_tail_sign 0 (hz.trans ht))
  have hc :=
    middle_rat_residual_le hGRH.riemann B M (a := a) (b := b) (κ := κ) (x := x) (s := s) (β :=
      61 / 1000) (by norm_num only [a]) hk hsc (middle_k141_tail_sign 0 hz)
      (middle_k141_tail_sign 1 hz) hM
  dsimp only at hc
  change
    _ ≤
      gaussianMidResidual s 0 (61 / 1000) (middleResidualRates a) (middleResidualProfiles a b κ B E)
        x at hc
  dsimp only [s] at hc
  rw [middle_residual_profiles_eq, sub_mul, ← direct_middle_reflected hx, ←
    direct_middle_conductor hx] at hc
  dsimp only [k141Profiles] at hres
  have hpole := middle_k141_half_point_lower
  have he₁ :
    0 ≤
      κ *
        (Real.exp (-(1 / 2) * (x + b)) * (middleK141Kernel.eval₂ (Rat.castHom ℝ) (a - 1 / 2)) ^ 2 /
          (a - 1 / 2) ^ 32) :=
    mul_nonneg hk
      (div_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
        (pow_nonneg (by norm_num only [a]) _))
  have he₂ :
    0 ≤
      κ *
        (Real.exp (-(5 / 2) * (x + b)) * (middleK141Kernel.eval₂ (Rat.castHom ℝ) (-(1 / 2))) ^ 2 /
          (-(1 / 2) : ℝ) ^ 32) :=
    mul_nonneg hk (div_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) (by norm_num only))
  have hsplit : Real.log n = L + δ := by
    dsimp only [L]; ring
  dsimp only at hs
  rw [hsplit] at hs
  dsimp only [s, a, b, κ, B, M, E] at hc he₁ he₂
  have hcost := mul_le_mul_of_nonneg_left hshift (by linarith only [hδ] : 0 ≤ 2 * δ)
  have hb :
    -(118 / 5 : ℝ) + (3 / 8 + 2 * ε) * δ < t + g + 3 * (23 / 100 - k141GammaCap (x + 7 / 2)) :=
    hbudget
  change g ≤ (61 / 1000 - k141BoundaryCost x) * (x / 2) ^ 2 + (1 / 10 - k141TailCap x) at hgain
  nlinarith only [hc, hres, hs, hcost, hpole, he₁, he₂, hgain, hb]

/-- Passage at a translated radius forces the K141 residual inequality
with the extra linear and reflected conductor costs. -/
private theorem k141_witness_of_shift (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime]
    [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    {δ t ε : ℝ} (hδ : 0 ≤ δ) (hL₀ : 0 < Real.log n - δ)
    (hlo : 20 ≤ Real.log ((gaussianDirectScale * (Real.log n - δ)) ^ 2))
    (hhi : Real.log ((gaussianDirectScale * (Real.log n - δ)) ^ 2) ≤ 25)
    (hres :
      t ≤
        gaussianMidResidual (7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale) 0 (61 / 1000)
          (middleResidualRates 2) k141Profiles
          (Real.log ((gaussianDirectScale * (Real.log n - δ)) ^ 2)))
    (hshift :
      let x := Real.log ((gaussianDirectScale * (Real.log n - δ)) ^ 2)
      (middleK141Norm : ℝ) * Real.exp (-2 * (x + 7 / 2)) *
          (middleK141Profile.map (Rat.castHom ℝ)).eval (x + 7 / 2) ≤
        ε)
    {g : ℝ}
    (hgain :
      let x := Real.log ((gaussianDirectScale * (Real.log n - δ)) ^ 2)
      g ≤ (107 / 10000) * (x / 2) ^ 2 + (1 / 10 - k141TailCap x))
    (hbudget :
      -(118 / 5 : ℝ) + (3 / 8 + 2 * ε) * δ <
        t + g +
          3 *
            (23 / 100 -
              k141GammaCap (Real.log ((gaussianDirectScale * (Real.log n - δ)) ^ 2) + 7 / 2))) :
    ∃ l : ℕ,
      l.Prime ∧
        (l : ℝ) ≤ (gaussianDirectScale * (Real.log n - δ)) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
  refine
    k141_witness_of_shift_adaptive hGRH hn ho hu hprod hp hq hr hδ hL₀ hlo hhi hres hshift ?_
      hbudget
  dsimp only at hgain ⊢
  have hcost :=
    mul_le_mul_of_nonneg_right
      (k141_boundary_cost_le (Real.log ((gaussianDirectScale * (Real.log n - δ)) ^ 2)))
      (sq_nonneg (Real.log ((gaussianDirectScale * (Real.log n - δ)) ^ 2) / 2))
  linarith only [hgain, hcost]

/-- Translate the input logarithm in the first K141 cell. The reflected
and main conductor charges allow a larger shift once the input logarithm reaches 59000. -/
public theorem middle_k141_shifted_first_gain
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : Real.log n ∈ Set.Icc (42411 : ℝ) 145000) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 21.59)
    (hgainRange : δ ≤ 21.425 ∨ 59000 ≤ Real.log n) :
    ∃ l : ℕ,
      l.Prime ∧
        (l : ℝ) ≤ (gaussianDirectScale * (Real.log n - δ)) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
  classical
  let L := Real.log n - δ
  let X := (gaussianDirectScale * L) ^ 2
  let x := Real.log X
  have hL₀ : 0 < L := by
    dsimp only [L]; linarith only [hL.1, hδ₁]
  have hr₀ : 0 < gaussianDirectScale := by norm_num only [gaussianDirectScale]
  have hx := direct_middle_exp_half hL₀
  change Real.exp (x / 2) = gaussianDirectScale * L at hx
  have hY₀ : Real.exp 10 ≤ (22027 : ℝ) := by
    simpa only [Rat.cast_ofNat] using
      middle_exp_le (x := 10) (U := 22027) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
  have hY₁ : (76000 : ℝ) ≤ Real.exp (45 / 4) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_le_exp (x := 45 / 4) (V := 76000) (by decide +kernel) (by decide +kernel)
  have hlo : 20 ≤ x := by
    have h :=
      (Real.exp_le_exp.mp
        (hY₀.trans
          ((show (22027 : ℝ) ≤ gaussianDirectScale * L by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.1, hδ₁]).trans_eq
            hx.symm)))
    linarith only [h]
  have hhi : x ≤ 45 / 2 := by
    have h :=
      Real.exp_le_exp.mp
        (hx.trans_le
          ((show gaussianDirectScale * L ≤ (76000 : ℝ) by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.2, hδ]).trans
            hY₁))
    linarith only [h]
  rcases hgainRange with hsmall | hlarge
  · exact
      k141_witness_of_shift hGRH hn ho hu hprod hp hq hr hδ hL₀ hlo (hhi.trans (by norm_num only))
        (k141_first_residual_ge ⟨hlo, hhi⟩) (k141_reflected_shift_bound hlo hhi) (g := 107 / 100)
        (by
          change 107 / 100 ≤ (107 / 10000) * (x / 2) ^ 2 + (1 / 10 - k141TailCap x)
          have hs :=
            pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 10)
              (show 10 ≤ x / 2 by linarith only [hlo]) 2
          linarith only [hs, k141_tail_cap_le x])
        (by linarith only [hsmall, k141_gamma_cap_le (x + 7 / 2)])
  · have hY₂ : Real.exp (103 / 10) ≤ (30000 : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using
        middle_exp_le (x := 103 / 10) (U := 30000) (by decide +kernel) (by decide +kernel)
          (by decide +kernel)
    have hxl : 103 / 10 ≤ x / 2 :=
      Real.exp_le_exp.mp
        (hY₂.trans
          ((show (30000 : ℝ) ≤ gaussianDirectScale * L by
                dsimp only [L, gaussianDirectScale]; linarith only [hlarge, hδ₁]).trans_eq
            hx.symm))
    exact
      k141_witness_of_shift hGRH hn ho hu hprod hp hq hr hδ hL₀ hlo (hhi.trans (by norm_num only))
        (k141_first_residual_ge ⟨hlo, hhi⟩) (k141_reflected_shift_bound hlo hhi) (g := 1135 / 1000)
        (by
          change 1135 / 1000 ≤ (107 / 10000) * (x / 2) ^ 2 + (1 / 10 - k141TailCap x)
          have hs := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 103 / 10) hxl 2
          linarith only [hs, k141_tail_cap_le x])
        (by linarith only [hδ₁, k141_gamma_cap_le (x + 7 / 2)])

/-- Translate the input logarithm in the first K141 cell. The reflected
and main conductor charges fit a shift of 21.425 once the forward gain is retained. -/
public theorem middle_k141_shifted_first_cell
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : Real.log n ∈ Set.Icc (42411 : ℝ) 145000) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 21.425) :
    ∃ l : ℕ,
      l.Prime ∧
        (l : ℝ) ≤ (gaussianDirectScale * (Real.log n - δ)) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
  exact
    middle_k141_shifted_first_gain hGRH hn ho hu hprod hp hq hr hL hδ (hδ₁.trans (by norm_num only))
      (Or.inl hδ₁)

/-- The sharper reflected bound permits translations up to twenty-two
through input logarithm 192250 on the certified K141 transition. -/
public theorem middle_k141_shifted_next
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : Real.log n ∈ Set.Icc (145000 : ℝ) 192250) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 89 / 4) :
    ∃ l : ℕ,
      l.Prime ∧
        (l : ℝ) ≤ (gaussianDirectScale * (Real.log n - δ)) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
  let L := Real.log n - δ
  let x := Real.log ((gaussianDirectScale * L) ^ 2)
  have hL₀ : 0 < L := by
    dsimp only [L]; linarith only [hL.1, hδ₁]
  have hx := direct_middle_exp_half hL₀
  change Real.exp (x / 2) = gaussianDirectScale * L at hx
  have hY₀ : Real.exp 11 ≤ (60000 : ℝ) := by
    simpa only [Rat.cast_ofNat] using
      middle_exp_le (x := 11) (U := 60000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
  have hY₁ : (99920 : ℝ) ≤ Real.exp (921 / 80) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_le_exp (x := 921 / 80) (V := 99920) (by decide +kernel) (by decide +kernel)
  have hlo : 22 ≤ x := by
    have h :=
      Real.exp_le_exp.mp
        (hY₀.trans
          ((show (60000 : ℝ) ≤ gaussianDirectScale * L by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.1, hδ₁]).trans_eq
            hx.symm))
    linarith only [h]
  have hhi : x ≤ 921 / 40 := by
    have h :=
      Real.exp_le_exp.mp
        (hx.trans_le
          ((show gaussianDirectScale * L ≤ (99920 : ℝ) by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.2, hδ]).trans
            hY₁))
    linarith only [h]
  exact
    k141_witness_of_shift hGRH hn ho hu hprod hp hq hr hδ hL₀
      ((by norm_num only : (20 : ℝ) ≤ 22).trans hlo) (hhi.trans (by norm_num only))
      (k141_extended_residual_ge ⟨hlo, hhi⟩)
      (k141_reflected_transition_bound hlo (hhi.trans (by norm_num only))) (g := 0)
      (add_nonneg (by positivity) (sub_nonneg.mpr (k141_tail_cap_le x)))
      (by linarith only [hδ₁, k141_gamma_cap_le (x + 7 / 2)])

/-- Translate the trial radius by up to 45/2 on the final short K141 cell,
covering input logarithms from 191000 through 194400. -/
public theorem middle_k141_shifted_short
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : Real.log n ∈ Set.Icc (191000 : ℝ) 194400) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 45 / 2) :
    ∃ l : ℕ,
      l.Prime ∧
        (l : ℝ) ≤ (gaussianDirectScale * (Real.log n - δ)) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
  let L := Real.log n - δ
  let x := Real.log ((gaussianDirectScale * L) ^ 2)
  have hL₀ : 0 < L := by
    dsimp only [L]; linarith only [hL.1, hδ₁]
  have hx := direct_middle_exp_half hL₀
  change Real.exp (x / 2) = gaussianDirectScale * L at hx
  have hY₀ : Real.exp (23 / 2) ≤ (99000 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_exp_le (x := 23 / 2) (U := 99000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
  have hY₁ : (101100 : ℝ) ≤ Real.exp (461 / 40) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_le_exp (x := 461 / 40) (V := 101100) (by decide +kernel) (by decide +kernel)
  have hlo : 23 ≤ x := by
    have h :=
      Real.exp_le_exp.mp
        (hY₀.trans
          ((show (99000 : ℝ) ≤ gaussianDirectScale * L by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.1, hδ₁]).trans_eq
            hx.symm))
    linarith only [h]
  have hhi : x ≤ 461 / 20 := by
    have h :=
      Real.exp_le_exp.mp
        (hx.trans_le
          ((show gaussianDirectScale * L ≤ (101100 : ℝ) by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.2, hδ]).trans
            hY₁))
    linarith only [h]
  exact
    k141_witness_of_shift hGRH hn ho hu hprod hp hq hr hδ hL₀
      ((by norm_num only : (20 : ℝ) ≤ 23).trans hlo) (hhi.trans (by norm_num only))
      (k141_short_residual_ge ⟨hlo, hhi⟩)
      (k141_reflected_transition_bound ((by norm_num only : (22 : ℝ) ≤ 23).trans hlo)
        (hhi.trans (by norm_num only)))
      (g := 0) (add_nonneg (by positivity) (sub_nonneg.mpr (k141_tail_cap_le x)))
      (by linarith only [hδ₁, k141_gamma_cap_le (x + 7 / 2)])

/-- Translate the trial radius by up to 49/2 on the final short K141 cell,
covering input logarithms from 194000 through 211700. -/
public theorem middle_k141_shifted_final
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : Real.log n ∈ Set.Icc (194000 : ℝ) 211700) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 49 / 2) :
    ∃ l : ℕ,
      l.Prime ∧
        (l : ℝ) ≤ (gaussianDirectScale * (Real.log n - δ)) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
  let L := Real.log n - δ
  let x := Real.log ((gaussianDirectScale * L) ^ 2)
  have hL₀ : 0 < L := by
    dsimp only [L]; linarith only [hL.1, hδ₁]
  have hx := direct_middle_exp_half hL₀
  change Real.exp (x / 2) = gaussianDirectScale * L at hx
  have hY₀ : Real.exp (23 / 2) ≤ (99000 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_exp_le (x := 23 / 2) (U := 99000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
  have hY₁ : (110100 : ℝ) ≤ Real.exp (929 / 80) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_le_exp (x := 929 / 80) (V := 110100) (by decide +kernel) (by decide +kernel)
  have hlo : 23 ≤ x := by
    have h :=
      Real.exp_le_exp.mp
        (hY₀.trans
          ((show (99000 : ℝ) ≤ gaussianDirectScale * L by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.1, hδ₁]).trans_eq
            hx.symm))
    linarith only [h]
  have hhi : x ≤ 929 / 40 := by
    have h :=
      Real.exp_le_exp.mp
        (hx.trans_le
          ((show gaussianDirectScale * L ≤ (110100 : ℝ) by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.2, hδ]).trans
            hY₁))
    linarith only [h]
  exact
    k141_witness_of_shift hGRH hn ho hu hprod hp hq hr hδ hL₀
      ((by norm_num only : (20 : ℝ) ≤ 23).trans hlo) (hhi.trans (by norm_num only))
      (k141_final_residual_ge ⟨hlo, hhi⟩)
      (k141_reflected_transition_bound ((by norm_num only : (22 : ℝ) ≤ 23).trans hlo)
        (hhi.trans (by norm_num only)))
      (g := 1)
      (by
        change 1 ≤ (107 / 10000) * (x / 2) ^ 2 + (1 / 10 - k141TailCap x)
        apply le_trans _ (le_add_of_nonneg_right (sub_nonneg.mpr (k141_tail_cap_le x)))
        have hsquare :=
          pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 23 / 2)
            (show (23 : ℝ) / 2 ≤ x / 2 by linarith only [hlo]) 2
        linarith only [hsquare])
      (by linarith only [hδ₁, k141_gamma_cap_le (x + 7 / 2)])

/-- Translate the trial radius by up to 662/25 on the final short K141 cell,
covering input logarithms from 211000 through 228800. -/
public theorem middle_k141_shifted_gamma
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : Real.log n ∈ Set.Icc (211000 : ℝ) 228800) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 662 / 25) :
    ∃ l : ℕ,
      l.Prime ∧
        (l : ℝ) ≤ (gaussianDirectScale * (Real.log n - δ)) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
  let L := Real.log n - δ
  let x := Real.log ((gaussianDirectScale * L) ^ 2)
  have hL₀ : 0 < L := by
    dsimp only [L]; linarith only [hL.1, hδ₁]
  have hx := direct_middle_exp_half hL₀
  change Real.exp (x / 2) = gaussianDirectScale * L at hx
  have hY₀ : Real.exp (23 / 2) ≤ (99000 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_exp_le (x := 23 / 2) (U := 99000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
  have hY₁ : (118902 : ℝ) ≤ Real.exp (935 / 80) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_le_exp (x := 935 / 80) (V := 118902) (by decide +kernel) (by decide +kernel)
  have hlo : 23 ≤ x := by
    have h :=
      Real.exp_le_exp.mp
        (hY₀.trans
          ((show (99000 : ℝ) ≤ gaussianDirectScale * L by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.1, hδ₁]).trans_eq
            hx.symm))
    linarith only [h]
  have hhi : x ≤ 935 / 40 := by
    have h :=
      Real.exp_le_exp.mp
        (hx.trans_le
          ((show gaussianDirectScale * L ≤ (118902 : ℝ) by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.2, hδ]).trans
            hY₁))
    linarith only [h]
  exact
    k141_witness_of_shift hGRH hn ho hu hprod hp hq hr hδ hL₀
      ((by norm_num only : (20 : ℝ) ≤ 23).trans hlo) (hhi.trans (by norm_num only))
      (k141_gamma_residual_ge ⟨hlo, hhi⟩)
      (k141_reflected_transition_bound ((by norm_num only : (22 : ℝ) ≤ 23).trans hlo)
        (hhi.trans (by norm_num only)))
      (g := 21 / 20)
      (by
        change 21 / 20 ≤ (107 / 10000) * (x / 2) ^ 2 + (1 / 10 - k141TailCap x)
        apply le_trans _ (le_add_of_nonneg_right (sub_nonneg.mpr (k141_tail_cap_le x)))
        have hsquare :=
          pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 23 / 2)
            (show (23 : ℝ) / 2 ≤ x / 2 by linarith only [hlo]) 2
        linarith only [hsquare])
      (by
        have hcap : k141GammaCap (x + 7 / 2) = 6 / 1000 := by
          rw [k141GammaCap, ite_eq_right (by linarith only [hlo])]
        change
          -(118 / 5 : ℝ) + (3 / 8 + 2 * (1 / 1000)) * δ <
            -1917 / 125 + 21 / 20 + 3 * (23 / 100 - k141GammaCap (x + 7 / 2))
        rw [hcap]
        linarith only [hδ₁])

/-- The short right-hand K141 cell supports shifts up to 27.752 through log 243720. -/
public theorem middle_k141_shifted_last
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : Real.log n ∈ Set.Icc (228000 : ℝ) 243720) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 27.752) :
    ∃ l : ℕ,
      l.Prime ∧
        (l : ℝ) ≤ (gaussianDirectScale * (Real.log n - δ)) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
  let L := Real.log n - δ
  let x := Real.log ((gaussianDirectScale * L) ^ 2)
  have hL₀ : 0 < L := by
    dsimp only [L]; linarith only [hL.1, hδ₁]
  have hx := direct_middle_exp_half hL₀
  change Real.exp (x / 2) = gaussianDirectScale * L at hx
  have hY₀ : Real.exp (467 / 40) ≤ (118000 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_exp_le (x := 467 / 40) (U := 118000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
  have hY₁ : (126700 : ℝ) ≤ Real.exp (47 / 4) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_le_exp (x := 47 / 4) (V := 126700) (by decide +kernel) (by decide +kernel)
  have hlo : 467 / 20 ≤ x := by
    have h :=
      Real.exp_le_exp.mp
        (hY₀.trans
          ((show (118000 : ℝ) ≤ gaussianDirectScale * L by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.1, hδ₁]).trans_eq
            hx.symm))
    linarith only [h]
  have hhi : x ≤ 47 / 2 := by
    have h :=
      Real.exp_le_exp.mp
        (hx.trans_le
          ((show gaussianDirectScale * L ≤ (126700 : ℝ) by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.2, hδ]).trans
            hY₁))
    linarith only [h]
  exact
    k141_witness_of_shift hGRH hn ho hu hprod hp hq hr hδ hL₀
      ((by norm_num only : (20 : ℝ) ≤ 467 / 20).trans hlo) (hhi.trans (by norm_num only))
      (k141_last_residual_ge ⟨hlo, hhi⟩)
      (k141_reflected_last_bound ((by norm_num only : (23 : ℝ) ≤ 467 / 20).trans hlo)
        (hhi.trans (by norm_num only)))
      (g := 309 / 200)
      (by
        change 309 / 200 ≤ (107 / 10000) * (x / 2) ^ 2 + (1 / 10 - k141TailCap x)
        rw [k141TailCap, ite_eq_left (by linarith only [hlo])]
        have hsquare :=
          pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 467 / 40)
            (show (467 : ℝ) / 40 ≤ x / 2 by linarith only [hlo]) 2
        linarith only [hsquare])
      (by
        have hcap : k141GammaCap (x + 7 / 2) = 6 / 1000 := by
          rw [k141GammaCap, ite_eq_right (by linarith only [hlo])]
        change
          -(118 / 5 : ℝ) + (3 / 8 + 2 * (7 / 100000)) * δ <
            -7703 / 500 + 309 / 200 + 3 * (23 / 100 - k141GammaCap (x + 7 / 2))
        rw [hcap]
        linarith only [hδ₁])

/-- The short right-hand K141 cell supports shifts up to 27.78 through log 243900. -/
public theorem middle_k141_shifted_edge
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : Real.log n ∈ Set.Icc (243300 : ℝ) 243900) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 27.78) :
    ∃ l : ℕ,
      l.Prime ∧
        (l : ℝ) ≤ (gaussianDirectScale * (Real.log n - δ)) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
  let L := Real.log n - δ
  let x := Real.log ((gaussianDirectScale * L) ^ 2)
  have hL₀ : 0 < L := by
    dsimp only [L]; linarith only [hL.1, hδ₁]
  have hx := direct_middle_exp_half hL₀
  change Real.exp (x / 2) = gaussianDirectScale * L at hx
  have hY₀ : Real.exp (469 / 40) ≤ (123700 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_exp_le (x := 469 / 40) (U := 123700) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
  have hY₁ : (126750 : ℝ) ≤ Real.exp (47 / 4) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_le_exp (x := 47 / 4) (V := 126750) (by decide +kernel) (by decide +kernel)
  have hlo : 469 / 20 ≤ x := by
    have h :=
      Real.exp_le_exp.mp
        (hY₀.trans
          ((show (123700 : ℝ) ≤ gaussianDirectScale * L by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.1, hδ₁]).trans_eq
            hx.symm))
    linarith only [h]
  have hhi : x ≤ 47 / 2 := by
    have h :=
      Real.exp_le_exp.mp
        (hx.trans_le
          ((show gaussianDirectScale * L ≤ (126750 : ℝ) by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.2, hδ]).trans
            hY₁))
    linarith only [h]
  exact
    k141_witness_of_shift hGRH hn ho hu hprod hp hq hr hδ hL₀
      ((by norm_num only : (20 : ℝ) ≤ 469 / 20).trans hlo) (hhi.trans (by norm_num only))
      (k141_last_residual_ge ⟨(by norm_num only : (467 : ℝ) / 20 ≤ 469 / 20).trans hlo, hhi⟩)
      (k141_reflected_last_bound ((by norm_num only : (23 : ℝ) ≤ 469 / 20).trans hlo)
        (hhi.trans (by norm_num only)))
      (g := 1557 / 1000)
      (by
        change 1557 / 1000 ≤ (107 / 10000) * (x / 2) ^ 2 + (1 / 10 - k141TailCap x)
        rw [k141TailCap, ite_eq_left (by linarith only [hlo])]
        have hsquare :=
          pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 469 / 40)
            (show (469 : ℝ) / 40 ≤ x / 2 by linarith only [hlo]) 2
        linarith only [hsquare])
      (by
        have hcap : k141GammaCap (x + 7 / 2) = 6 / 1000 := by
          rw [k141GammaCap, ite_eq_right (by linarith only [hlo])]
        change
          -(118 / 5 : ℝ) + (3 / 8 + 2 * (7 / 100000)) * δ <
            -7703 / 500 + 1557 / 1000 + 3 * (23 / 100 - k141GammaCap (x + 7 / 2))
        rw [hcap]
        linarith only [hδ₁])

/-- Certify the K141 cell straddling 47/2 by its rational endpoints and curvature. -/
private theorem k141_edge_residual_ge {x : ℝ} (hx : x ∈ Set.Icc (939 / 40 : ℝ) (941 / 40)) :
    -7699 / 500 ≤
      gaussianMidResidual (7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale) 0 (61 / 1000)
        (middleResidualRates 2) k141Profiles x := by
  let s : ℝ := 7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale
  let f := gaussianMidResidual s 0 (61 / 1000) (middleResidualRates 2) k141Profiles
  have hf := gaussian_mid_residual_deriv s 0 (61 / 1000) (middleResidualRates 2) k141Profiles
  have hg := gaussian_mid_residual_curv s (61 / 1000) (middleResidualRates 2) k141Profiles
  have hc : ContinuousOn f (Set.Icc (939 / 40 : ℝ) (941 / 40)) := fun t _ ↦
    (hf t).continuousAt.continuousWithinAt
  have hleft :=
    endpoint_le_at 139 40 939 3756 2817 (by decide) (by norm_num only) (by norm_num only)
      (by norm_num only) (by decide +kernel) (by decide +kernel)
  have hright :=
    endpoint_le_at 141 40 941 3764 2823 (by decide) (by norm_num only) (by norm_num only)
      (by norm_num only) (by decide +kernel) (by decide +kernel)
  have hl :=
    (Rat.cast_le (K := ℝ)).mpr
      (by decide +kernel : (-15397 / 1000 : ℚ) ≤ endpointValueAt 139 40 939 3756 2817)
  have hr :=
    (Rat.cast_le (K := ℝ)).mpr
      (by decide +kernel : (-15397 / 1000 : ℚ) ≤ endpointValueAt 141 40 941 3764 2823)
  have hl' : -15397 / 1000 ≤ f (939 / 40) := by
    dsimp only [f, s, k141Profiles]
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Int.cast_ofNat,
      Nat.cast_ofNat] at hl hleft ⊢
    exact hl.trans hleft
  have hr' : -15397 / 1000 ≤ f (941 / 40) := by
    dsimp only [f, s, k141Profiles]
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Int.cast_ofNat,
      Nat.cast_ofNat] at hr hright ⊢
    exact hr.trans hright
  have hcurv (t : ℝ) (ht : t ∈ Set.Ioo (939 / 40 : ℝ) (941 / 40)) := by
    have hk : (curvatureValue 8 3680 2760 : ℝ) ≤ 2 := by
      exact_mod_cast (show curvatureValue 8 3680 2760 ≤ 2 by decide +kernel)
    exact
      (curvature_le (x := t) (l := 23) 8 3680 2760 (by decide) (by linarith only [ht.1])
            (by linarith only [ht.1])
            (by
              norm_num only [Int.cast_ofNat]; linarith only [ht.2])
            (by norm_num only) (by norm_num only) (by decide +kernel) (by decide +kernel)).trans
        hk
  have he :=
    Analysis.cell_lower_of_curvature hx (by norm_num only : (0 : ℝ) ≤ 2) hc (fun t _ ↦ hf t)
      (fun t _ ↦ hg t) hcurv hl' hr'
  change -7699 / 500 ≤ f x
  linarith only [he]

/-- Bound the reflected charge on the cell extending above 47/2. -/
private theorem k141_reflected_edge_bound {x : ℝ} (hl : 939 / 40 ≤ x) (hh : x ≤ 941 / 40) :
    (middleK141Norm : ℝ) * Real.exp (-2 * (x + 7 / 2)) *
        (middleK141Profile.map (Rat.castHom ℝ)).eval (x + 7 / 2) ≤
      7 / 100000 := by
  let B := middleK141Profile.map (Rat.castHom ℝ)
  have hupper : middleK141Profile.eval (1081 / 40) ≤ (2000000000000000000000 : ℚ) := by
    rw [Polynomial.eval_eq_sum_range' (n := 32) (Nat.lt_succ_of_le middle_k141_comp_profile.1),
      middleK141Profile]
    simp only [BData.poly_coeff_all 31 (by decide +kernel)]
    decide +kernel
  have hcast := (Rat.cast_le (K := ℝ)).mpr hupper
  change (Rat.castHom ℝ) (middleK141Profile.eval (1081 / 40)) ≤ _ at hcast
  rw [← Polynomial.eval_map_apply] at hcast
  norm_num only [Rat.coe_castHom, Rat.cast_div, Rat.cast_ofNat] at hcast
  have hB : B.eval (x + 7 / 2) ≤ 2000000000000000000000 :=
    (k141_profile_mono (by linarith only [hl] : 20 ≤ x + 7 / 2)
          (by norm_num only : (20 : ℝ) ≤ 1081 / 40) (by linarith only [hh])).trans
      hcast
  have he : Real.exp (-2 * (x + 7 / 2)) ≤ 1 / (2 * 10 ^ 23) := by
    apply (Real.exp_le_exp.mpr (show -2 * (x + 7 / 2) ≤ -(539 / 10) by linarith only [hl])).trans
    have h := middle_le_exp (x := 539 / 40) (V := 700000) (by decide +kernel) (by decide +kernel)
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
    have h53 : 2 * (10 : ℝ) ^ 23 ≤ Real.exp (539 / 10) := by
      calc
        _ ≤ (700000 : ℝ) ^ 4 := by norm_num only
        _ ≤ Real.exp (539 / 40) ^ 4 := pow_le_pow_left₀ (by norm_num only) h 4
        _ = _ := by
          rw [← Real.exp_natCast_mul]; norm_num only [Nat.cast_ofNat]
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num only)).mpr h53
  have hk : (middleK141Norm : ℝ) ≤ 7 / 1000 := by
    norm_num only [middleK141Norm, Rat.cast_div, Rat.cast_ofNat]
  have hκ : (0 : ℝ) ≤ middleK141Norm := Rat.cast_nonneg.mpr (by decide +kernel)
  have hw := mul_le_mul hk he (Real.exp_nonneg _) (by norm_num only)
  exact
    (mul_le_mul hw hB (middle_k141_tail_sign 0 (by linarith only [hl])) (by norm_num only)).trans
      (by norm_num only)

/-- The short right-hand K141 cell supports shifts up to 27.823 through log 244340. -/
public theorem middle_k141_shifted_next_edge
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : Real.log n ∈ Set.Icc (243900 : ℝ) 244340) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 27.823) :
    ∃ l : ℕ,
      l.Prime ∧
        (l : ℝ) ≤ (gaussianDirectScale * (Real.log n - δ)) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
  let L := Real.log n - δ
  let x := Real.log ((gaussianDirectScale * L) ^ 2)
  have hL₀ : 0 < L := by
    dsimp only [L]; linarith only [hL.1, hδ₁]
  have hx := direct_middle_exp_half hL₀
  change Real.exp (x / 2) = gaussianDirectScale * L at hx
  have hY₀ : Real.exp (23499 / 2000) ≤ (126700 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_exp_le (x := 23499 / 2000) (U := 126700) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
  have hY₁ : (128300 : ℝ) ≤ Real.exp (941 / 80) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_le_exp (x := 941 / 80) (V := 128300) (by decide +kernel) (by decide +kernel)
  have hlo : 23499 / 1000 ≤ x := by
    have h :=
      Real.exp_le_exp.mp
        (hY₀.trans
          ((show (126700 : ℝ) ≤ gaussianDirectScale * L by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.1, hδ₁]).trans_eq
            hx.symm))
    linarith only [h]
  have hhi : x ≤ 941 / 40 := by
    have h :=
      Real.exp_le_exp.mp
        (hx.trans_le
          ((show gaussianDirectScale * L ≤ (128300 : ℝ) by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.2, hδ]).trans
            hY₁))
    linarith only [h]
  exact
    k141_witness_of_shift hGRH hn ho hu hprod hp hq hr hδ hL₀
      ((by norm_num only : (20 : ℝ) ≤ 23499 / 1000).trans hlo) (hhi.trans (by norm_num only))
      (k141_edge_residual_ge ⟨(by norm_num only : (939 : ℝ) / 40 ≤ 23499 / 1000).trans hlo, hhi⟩)
      (k141_reflected_edge_bound ((by norm_num only : (939 : ℝ) / 40 ≤ 23499 / 1000).trans hlo) hhi)
      (g := 7819 / 5000)
      (by
        change 7819 / 5000 ≤ (107 / 10000) * (x / 2) ^ 2 + (1 / 10 - k141TailCap x)
        rw [k141TailCap, ite_eq_left (by linarith only [hlo])]
        have hsquare :=
          pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 23499 / 2000)
            (show (23499 : ℝ) / 2000 ≤ x / 2 by linarith only [hlo]) 2
        linarith only [hsquare])
      (by
        have hcap : k141GammaCap (x + 7 / 2) = 6 / 1000 := by
          rw [k141GammaCap, ite_eq_right (by linarith only [hlo])]
        change
          -(118 / 5 : ℝ) + (3 / 8 + 2 * (7 / 100000)) * δ <
            -7699 / 500 + 7819 / 5000 + 3 * (23 / 100 - k141GammaCap (x + 7 / 2))
        rw [hcap]
        linarith only [hδ₁])

/-- The sharper signed Euler boundary supports shifts up to 27.9378 on logarithms
from 244340 through 245354 in the right-hand K141 cell. -/
public theorem middle_k141_shifted_euler_edge
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : Real.log n ∈ Set.Icc (244340 : ℝ) 245354) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 27.9378) :
    ∃ l : ℕ,
      l.Prime ∧
        (l : ℝ) ≤ (gaussianDirectScale * (Real.log n - δ)) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
  let L := Real.log n - δ
  let x := Real.log ((gaussianDirectScale * L) ^ 2)
  have hL₀ : 0 < L := by
    dsimp only [L]; linarith only [hL.1, hδ₁]
  have hx := direct_middle_exp_half hL₀
  change Real.exp (x / 2) = gaussianDirectScale * L at hx
  have hY₀ : Real.exp (47 / 4) ≤ (126760 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_exp_le (x := 47 / 4) (U := 126760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
  have hY₁ : (128300 : ℝ) ≤ Real.exp (941 / 80) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_le_exp (x := 941 / 80) (V := 128300) (by decide +kernel) (by decide +kernel)
  have hlo : 47 / 2 ≤ x := by
    have h :=
      Real.exp_le_exp.mp
        (hY₀.trans
          ((show (126760 : ℝ) ≤ gaussianDirectScale * L by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.1, hδ₁]).trans_eq
            hx.symm))
    linarith only [h]
  have hhi : x ≤ 941 / 40 := by
    have h :=
      Real.exp_le_exp.mp
        (hx.trans_le
          ((show gaussianDirectScale * L ≤ (128300 : ℝ) by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.2, hδ]).trans
            hY₁))
    linarith only [h]
  exact
    k141_witness_of_shift_adaptive hGRH hn ho hu hprod hp hq hr hδ hL₀
      ((by norm_num only : (20 : ℝ) ≤ 47 / 2).trans hlo) (hhi.trans (by norm_num only))
      (k141_edge_residual_ge ⟨(by norm_num only : (939 : ℝ) / 40 ≤ 47 / 2).trans hlo, hhi⟩)
      (k141_reflected_edge_bound ((by norm_num only : (939 : ℝ) / 40 ≤ 47 / 2).trans hlo) hhi) (g :=
      8033 / 5000)
      (by
        change
          8033 / 5000 ≤ (61 / 1000 - k141BoundaryCost x) * (x / 2) ^ 2 + (1 / 10 - k141TailCap x)
        rw [k141BoundaryCost, ite_eq_left (hhi.trans (by norm_num only)), k141TailCap,
          ite_eq_left (by linarith only [hlo])]
        have hsquare :=
          pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 47 / 4)
            (show (47 : ℝ) / 4 ≤ x / 2 by linarith only [hlo]) 2
        linarith only [hsquare])
      (by
        have hcap : k141GammaCap (x + 7 / 2) = 6 / 1000 := by
          rw [k141GammaCap, ite_eq_right (by linarith only [hlo])]
        change
          -(118 / 5 : ℝ) + (3 / 8 + 2 * (7 / 100000)) * δ <
            -7699 / 500 + 8033 / 5000 + 3 * (23 / 100 - k141GammaCap (x + 7 / 2))
        rw [hcap]
        linarith only [hδ₁])

/-- On the upper part of the last K141 cell, a larger positive correction
permits translation by 6947/250 through input logarithm 240125. -/
public theorem middle_k141_shifted_upper_last
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : Real.log n ∈ Set.Icc (239800 : ℝ) 240125) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 6947 / 250) :
    ∃ l : ℕ,
      l.Prime ∧
        (l : ℝ) ≤ (gaussianDirectScale * (Real.log n - δ)) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
  let L := Real.log n - δ
  let x := Real.log ((gaussianDirectScale * L) ^ 2)
  have hL₀ : 0 < L := by
    dsimp only [L]; linarith only [hL.1, hδ₁]
  have hx := direct_middle_exp_half hL₀
  change Real.exp (x / 2) = gaussianDirectScale * L at hx
  have hY₀ : Real.exp (4693 / 400) ≤ (124570 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_exp_le (x := 4693 / 400) (U := 124570) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
  have hY₁ : (125000 : ℝ) ≤ Real.exp (47 / 4) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_le_exp (x := 47 / 4) (V := 125000) (by decide +kernel) (by decide +kernel)
  have hlo : 4693 / 200 ≤ x := by
    have h :=
      Real.exp_le_exp.mp
        (hY₀.trans
          ((show (124570 : ℝ) ≤ gaussianDirectScale * L by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.1, hδ₁]).trans_eq
            hx.symm))
    linarith only [h]
  have hhi : x ≤ 47 / 2 := by
    have h :=
      Real.exp_le_exp.mp
        (hx.trans_le
          ((show gaussianDirectScale * L ≤ (125000 : ℝ) by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.2, hδ]).trans
            hY₁))
    linarith only [h]
  exact
    k141_witness_of_shift hGRH hn ho hu hprod hp hq hr hδ hL₀
      ((by norm_num only : (20 : ℝ) ≤ 4693 / 200).trans hlo) (hhi.trans (by norm_num only))
      (k141_last_residual_ge ⟨(by norm_num only : (467 / 20 : ℝ) ≤ 4693 / 200).trans hlo, hhi⟩)
      (k141_reflected_last_bound ((by norm_num only : (23 : ℝ) ≤ 4693 / 200).trans hlo)
        (hhi.trans (by norm_num only)))
      (g := 1559 / 1000)
      (by
        change 1559 / 1000 ≤ (107 / 10000) * (x / 2) ^ 2 + (1 / 10 - k141TailCap x)
        rw [k141TailCap, ite_eq_left (by linarith only [hlo])]
        have hsquare :=
          pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 4693 / 400)
            (show (4693 : ℝ) / 400 ≤ x / 2 by linarith only [hlo]) 2
        linarith only [hsquare])
      (by
        have hcap : k141GammaCap (x + 7 / 2) = 6 / 1000 := by
          rw [k141GammaCap, ite_eq_right (by linarith only [hlo])]
        change
          -(118 / 5 : ℝ) + (3 / 8 + 2 * (7 / 100000)) * δ <
            -7703 / 500 + 1559 / 1000 + 3 * (23 / 100 - k141GammaCap (x + 7 / 2))
        rw [hcap]
        linarith only [hδ₁])

/-- A short cell at the upper end of the K141 range retains the tighter
residual supplied by two nearby rational endpoint checks. -/
private theorem k141_upper_tail_residual_ge {x : ℝ} (hx : x ∈ Set.Icc (469 / 20 : ℝ) (939 / 40)) :
    -15361 / 1000 ≤
      gaussianMidResidual (7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale) 0 (61 / 1000)
        (middleResidualRates 2) k141Profiles x := by
  let s : ℝ := 7215924929 / 10 ^ 10 - 3 / 8 / gaussianDirectScale
  let f := gaussianMidResidual s 0 (61 / 1000) (middleResidualRates 2) k141Profiles
  have hf := gaussian_mid_residual_deriv s 0 (61 / 1000) (middleResidualRates 2) k141Profiles
  have hg := gaussian_mid_residual_curv s (61 / 1000) (middleResidualRates 2) k141Profiles
  have hc : ContinuousOn f (Set.Icc (469 / 20 : ℝ) (939 / 40)) := fun t _ ↦
    (hf t).continuousAt.continuousWithinAt
  have hleft :=
    endpoint_le_at 138 40 938 3752 2814 (by decide) (by norm_num only) (by norm_num only)
      (by norm_num only) (by decide +kernel) (by decide +kernel)
  have hright :=
    endpoint_le_at 139 40 939 3756 2817 (by decide) (by norm_num only) (by norm_num only)
      (by norm_num only) (by decide +kernel) (by decide +kernel)
  have hl :=
    (Rat.cast_le (K := ℝ)).mpr
      (by decide +kernel : (-384 / 25 : ℚ) ≤ endpointValueAt 138 40 938 3752 2814)
  have hr :=
    (Rat.cast_le (K := ℝ)).mpr
      (by decide +kernel : (-384 / 25 : ℚ) ≤ endpointValueAt 139 40 939 3756 2817)
  have hl' : -384 / 25 ≤ f (469 / 20) := by
    dsimp only [f, s, k141Profiles]
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Int.cast_ofNat,
      Nat.cast_ofNat] at hl hleft ⊢
    exact hl.trans hleft
  have hr' : -384 / 25 ≤ f (939 / 40) := by
    dsimp only [f, s, k141Profiles]
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Int.cast_ofNat,
      Nat.cast_ofNat] at hr hright ⊢
    exact hr.trans hright
  have hcurv (t : ℝ) (ht : t ∈ Set.Ioo (469 / 20 : ℝ) (939 / 40)) := by
    have hk : (curvatureValue 7 3680 2760 : ℝ) ≤ 2 := by
      exact_mod_cast (show curvatureValue 7 3680 2760 ≤ 2 by decide +kernel)
    exact
      (curvature_le (x := t) (l := 23) 7 3680 2760 (by decide) (by linarith only [ht.1])
            (by linarith only [ht.1])
            (by
              norm_num only [Int.cast_ofNat]; linarith only [ht.2])
            (by norm_num only) (by norm_num only) (by decide +kernel) (by decide +kernel)).trans
        hk
  have he :=
    Analysis.cell_lower_of_curvature hx (by norm_num only : (0 : ℝ) ≤ 2) hc (fun t _ ↦ hf t)
      (fun t _ ↦ hg t) hcurv hl' hr'
  change -15361 / 1000 ≤ f x
  linarith only [he]

/-- The narrow K141 tail cell permits a shift between 27 and 697/25
through input logarithm 240900. -/
public theorem middle_k141_shifted_tail_cell
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : Real.log n ∈ Set.Icc (240125 : ℝ) 240900) {δ : ℝ} (hδlo : 27 ≤ δ) (hδ₁ : δ ≤ 697 / 25) :
    ∃ l : ℕ,
      l.Prime ∧
        (l : ℝ) ≤ (gaussianDirectScale * (Real.log n - δ)) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
  have hδ : 0 ≤ δ := zero_le_one.trans ((by norm_num only : (1 : ℝ) ≤ 27).trans hδlo)
  let L := Real.log n - δ
  let x := Real.log ((gaussianDirectScale * L) ^ 2)
  have hL₀ : 0 < L := by
    dsimp only [L]; linarith only [hL.1, hδ₁]
  have hx := direct_middle_exp_half hL₀
  change Real.exp (x / 2) = gaussianDirectScale * L at hx
  have hY₀ : Real.exp (4693 / 400) ≤ (124570 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_exp_le (x := 4693 / 400) (U := 124570) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
  have hY₁ : (125178 : ℝ) ≤ Real.exp (939 / 80) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      middle_le_exp (x := 939 / 80) (V := 125178) (by decide +kernel) (by decide +kernel)
  have hlo : 4693 / 200 ≤ x := by
    have h :=
      Real.exp_le_exp.mp
        (hY₀.trans
          ((show (124570 : ℝ) ≤ gaussianDirectScale * L by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.1, hδ₁]).trans_eq
            hx.symm))
    linarith only [h]
  have hhi : x ≤ 939 / 40 := by
    have h :=
      Real.exp_le_exp.mp
        (hx.trans_le
          ((show gaussianDirectScale * L ≤ (125178 : ℝ) by
                dsimp only [L, gaussianDirectScale]; linarith only [hL.2, hδlo]).trans
            hY₁))
    linarith only [h]
  exact
    k141_witness_of_shift hGRH hn ho hu hprod hp hq hr hδ hL₀
      ((by norm_num only : (20 : ℝ) ≤ 4693 / 200).trans hlo) (hhi.trans (by norm_num only))
      (k141_upper_tail_residual_ge
        ⟨(by norm_num only : (469 / 20 : ℝ) ≤ 4693 / 200).trans hlo, hhi⟩)
      (k141_reflected_last_bound ((by norm_num only : (23 : ℝ) ≤ 4693 / 200).trans hlo)
        (hhi.trans (by norm_num only)))
      (g := 1559 / 1000)
      (by
        change 1559 / 1000 ≤ (107 / 10000) * (x / 2) ^ 2 + (1 / 10 - k141TailCap x)
        rw [k141TailCap, ite_eq_left (by linarith only [hlo])]
        have hsquare :=
          pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 4693 / 400)
            (show (4693 : ℝ) / 400 ≤ x / 2 by linarith only [hlo]) 2
        linarith only [hsquare])
      (by
        have hcap : k141GammaCap (x + 7 / 2) = 6 / 1000 := by
          rw [k141GammaCap, ite_eq_right (by linarith only [hlo])]
        change
          -(118 / 5 : ℝ) + (3 / 8 + 2 * (7 / 100000)) * δ <
            -15361 / 1000 + 1559 / 1000 + 3 * (23 / 100 - k141GammaCap (x + 7 / 2))
        rw [hcap]
        linarith only [hδ₁])

/-- The shift by nine used in the finite criterion through log 75000. -/
public theorem middle_k141_shifted_witness
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : Real.log n ∈ Set.Icc (42411 : ℝ) 75000) :
    ∃ l : ℕ,
      l.Prime ∧
        (l : ℝ) ≤ (gaussianDirectScale * (Real.log n - 9)) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
  exact
    middle_k141_shifted_first_cell hGRH hn ho hu hprod hp hq hr
      ⟨hL.1, hL.2.trans (by norm_num only)⟩ (by norm_num only) (by norm_num only)

/-- The transition residual supports a shift of twenty-one through log 179000. -/
public theorem middle_k141_shifted_transition
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : Real.log n ∈ Set.Icc (145000 : ℝ) 179000) :
    ∃ l : ℕ,
      l.Prime ∧
        (l : ℝ) ≤ (gaussianDirectScale * (Real.log n - 21)) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
  exact
    middle_k141_shifted_next hGRH hn ho hu hprod hp hq hr ⟨hL.1, hL.2.trans (by norm_num only)⟩
      (by norm_num only) (by norm_num only)

/-- A translation by one hundredth is available throughout the K141
input interval above the low-range bridge through log 42410. -/
public theorem middle_k141_shifted_full
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n p q r : ℕ} [NeZero p]
    [NeZero q] [NeZero r] [NeZero n] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)]
    [Fact (2 < q)] [Fact (2 < r)] (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hL : Real.log n ∈ Set.Icc (42411 : ℝ) 400000) :
    ∃ l : ℕ,
      l.Prime ∧
        (l : ℝ) ≤ (gaussianDirectScale * (Real.log n - 1 / 100)) ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (l : ZMod n) := by
  have hL' : Real.log n - 1 / 100 ∈ Set.Icc (42410 : ℝ) 400000 :=
    ⟨by linarith only [hL.1], by linarith only [hL.2]⟩
  have hx := gaussian_k141_log_range hL'
  let x := Real.log ((gaussianDirectScale * (Real.log n - 1 / 100)) ^ 2)
  exact
    k141_witness_of_shift hGRH hn ho hu hprod hp hq hr (by norm_num only) (by linarith only [hL.1])
      hx.1 hx.2 (middle_k141_residual_ge hx) (k141_reflected_full_bound hx.1 hx.2) (g := 0)
      (add_nonneg (by positivity) (sub_nonneg.mpr (k141_tail_cap_le x)))
      (by linarith only [k141_gamma_cap_le (x + 7 / 2)])

end PseudoPrime.PrimeTestBounds.MillerRabin
