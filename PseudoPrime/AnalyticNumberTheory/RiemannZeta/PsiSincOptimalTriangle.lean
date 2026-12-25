/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PsiSincOptimalMillion
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLowBlock
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBandBounds
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalExpBounds
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBandBounds
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleTangent
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleStationary
import PseudoPrime.Analysis.PreciseLogBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The optimal sinc bound using the low triangular phase grid -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A single tangent at log height 22 covers all three low cells.
The stationary comparison uses the same trial width on each of them. -/
private theorem optimal_gap {L t : ℝ} (hl : 13 ≤ L) (ht : 10 ≤ t)
    (hs : t + 2 * Real.log (3 * t) = L + 3.423658) :
    t ^ 2 + 4 * t + 4 * 1.114441474759 - L * (L - 4 * Real.log L + 4.9238) ≤ 2.418 * L + 8.64 := by
  have h :=
    Analysis.rational_precise_log_check_sound (N := 22) (j := 5) (n := 12) (lo := 3) (hi :=
      3092 / 1000) (by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  have hz : Real.log 22 - 0.66241 ≤ 2.43 := by linarith only [h.2]
  have hg :=
    triangle_gap_majorant 4.9238 hl ht hs (by norm_num only) trial_low (by norm_num only)
      (by norm_num only) hz
  linarith only [hg, hl]

/-- The cubic exponential comparison bounds the smoothing width
at every log height above a positive lower endpoint. -/
private theorem optimal_scale {L t k A d : ℝ} (hA : 0 < A) (hl : A ≤ L) (hu : t + 2 ≤ L)
    (hk : 0 < k) (hd : 0 < d) (hc : 3 ≤ d * (2 * 3) * k * A ^ 2)
    (he : k * L ^ 3 ≤ Real.exp (L / 2)) : triangleScale L t ≤ d := by
  have hp := hA.trans_le hl
  have h₁ :=
    hc.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hl 2)
        (mul_nonneg (mul_nonneg hd.le (by norm_num only)) hk.le))
  have h₂ := mul_le_mul_of_nonneg_right h₁ hp.le
  have h₃ := mul_le_mul_of_nonneg_left he (show 0 ≤ d * (2 * 3) by linarith only [hd])
  have h₄ := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (mul_pos hd (Real.exp_pos (L / 2))).le
  apply (div_le_iff₀ (mul_pos (mul_pos two_pos Real.pi_pos) (Real.exp_pos _))).mpr
  linarith only [hu, h₂, h₃, h₄]

/-- For each low log height choose one credit that covers both the
smoothing loss and attenuation of the 480 selected pairs. -/
private theorem optimal_credit {L : ℝ} (hl : 13.815 ≤ L) (hu : L ≤ 22) :
    ∃ r : ℝ,
      0 ≤ r ∧
        ∀ t : ℝ,
          10 ≤ t →
            t + 2 ≤ L →
            triangleScale L t ≤ 0.0066 →
            r + (triangleScale L t) ^ 2 / 36 * 426000 ≤ 2.577 ∧
              2.418 * L + 8.64 + 8 * Real.pi * triangleLoss L (triangleScale L t) ≤
                8 * Real.pi * r := by
  have hp : 13 ≤ L := by linarith only [hl]
  rcases le_total L 16 with h | h
  · refine ⟨2.05, by norm_num only, ?_⟩
    intro t ht ht' ha
    have he :=
      exp_cube_from (L := L) (k := 1 / 8) 6 (by norm_num only)
        (by
          norm_num only; linarith only [hl])
        (by norm_num only) (by norm_num only)
    have hpos : 0 ≤ triangleScale L t :=
      div_nonneg (by linarith only [ht]) (mul_pos (mul_pos two_pos Real.pi_pos) (Real.exp_pos _)).le
    constructor
    · linarith only [pow_le_pow_left₀ hpos ha 2]
    · linarith only [h, loss_le hp ht' (by norm_num only) he, Real.pi_gt_d2]
  rcases le_total L 18 with h' | h'
  · refine ⟨2.3, by norm_num only, ?_⟩
    intro t ht ht' _
    have he :=
      exp_cube_from (L := L) (k := 0.6) 8 (by norm_num only)
        (by
          norm_num only; exact h)
        (by norm_num only) (by norm_num only)
    have hs :=
      optimal_scale (d := 0.0033) (by norm_num only) h ht' (by norm_num only) (by norm_num only)
        (by norm_num only) he
    have hpos : 0 ≤ triangleScale L t :=
      div_nonneg (by linarith only [ht]) (mul_pos (mul_pos two_pos Real.pi_pos) (Real.exp_pos _)).le
    constructor
    · linarith only [pow_le_pow_left₀ hpos hs 2]
    · linarith only [h', loss_le hp ht' (by norm_num only) he, Real.pi_gt_d2]
  refine ⟨2.52, by norm_num only, ?_⟩
  intro t ht ht' _
  have he :=
    exp_cube_from (L := L) (k := 1) 9 (by norm_num only)
      (by
        norm_num only; exact h')
      zero_le_one (by norm_num only)
  have hs :=
    optimal_scale (d := 0.0016) (by norm_num only) h' ht' one_pos (by norm_num only)
      (by norm_num only) he
  have hpos : 0 ≤ triangleScale L t :=
    div_nonneg (by linarith only [ht]) (mul_pos (mul_pos two_pos Real.pi_pos) (Real.exp_pos _)).le
  constructor
  · linarith only [pow_le_pow_left₀ hpos hs 2]
  · linarith only [hu, loss_le hp ht' one_pos he, Real.pi_gt_d2]

/-- A nonnegative credit bounded by the attenuated mass surplus can
be subtracted from the cost of the triangular average. -/
private theorem credit_cost {n : ℕ} {g : Fin n → ℝ} {L t b r : ℝ} (hr : 0 ≤ r)
    (hc : r ≤ triangleMass g (triangleScale L t) - |trianglePhaseAverage g L b|)
    (hb : |b| = triangleScale L t) :
    let a := triangleScale L t
    triangleWindowCost g L t b ≤
      t / (2 * Real.pi) * Real.exp (2 * a / 3) + Real.exp (a / 6) * (∑' ρ, triangleZeroWeight a ρ) +
          2 / Real.exp (L / 2) -
        r := by
  have he :=
    Real.one_le_exp (div_nonneg ((abs_nonneg b).trans_eq hb) (by norm_num only : (0 : ℝ) ≤ 6))
  have h := mul_le_mul he hc hr (Real.exp_pos _).le
  dsimp only [triangleWindowCost]
  linarith only [h]

/-- The affine tangent and a credit covering its cost suffice for the
stationary comparison with the optimal sinc bound. -/
private theorem optimal_comparison {L t r : ℝ} (hl : 13 ≤ L) (ht : 10 ≤ t)
    (hs : t + 2 * Real.log (3 * t) = L + 3.423658)
    (hc : 2.418 * L + 8.64 + 8 * Real.pi * triangleLoss L (triangleScale L t) ≤ 8 * Real.pi * r) :
    triangleMain t + triangleLoss L (triangleScale L t) - 7 / 10000 - r ≤
      sincLogBound psiSincOptimal L := by
  have hπ : 0 < 8 * Real.pi := mul_pos (by norm_num only) Real.pi_pos
  have hb := mul_le_mul_of_nonneg_left psiSincOptimal_bounds.1.le (show 0 ≤ L by linarith only [hl])
  unfold triangleMain sincLogBound
  apply (le_div_iff₀ hπ).mpr
  rw [sub_mul, sub_mul, add_mul, show (8 : ℝ) * Real.pi = 2 * Real.pi * 4 by ring, ← mul_assoc,
    div_mul_cancel₀ _ (mul_pos two_pos Real.pi_pos).ne']
  linarith only [optimal_gap hl ht hs, hc, hb, Real.pi_pos]

/-- A certified phase band and enough credit for the tangent comparison
imply the optimal sinc inequality at any covered log height above one million. -/
private theorem optimal_of_band (hRH : RiemannHypothesis) {x : ℝ} (h : 1000000 ≤ x) {n : ℕ}
    {g : Fin n → ℝ} {A B M P D r : ℝ} (hg : BandData g A B M P D) (ha : A + 0.01 ≤ Real.log x)
    (hu : Real.log x + 0.01 ≤ B) (hr : 0 ≤ r)
    (hc :
      ∀ t : ℝ,
        10 ≤ t →
          t + 2 ≤ Real.log x →
          triangleScale (Real.log x) t ≤ 0.0066 →
          r + (triangleScale (Real.log x) t) ^ 2 / 36 * D ≤ M - P ∧
            2.418 * Real.log x + 8.64 +
                8 * Real.pi * triangleLoss (Real.log x) (triangleScale (Real.log x) t) ≤
              8 * Real.pi * r) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ sincLogBound psiSincOptimal (Real.log x) := by
  have hl : 13.815 ≤ Real.log x := by linarith only [(sinc_log_range h).1]
  refine psi_triangle_of_comparison (r := r) hRH triangle_log_moments hl ?_ ?_
  · intro t ht ht' a hw hs
    obtain ⟨b, hb, he⟩ :=
      triangle_window_of_raw hRH (triangle_raw_window hRH h) t ht ht' hw hs n g hg.1 hg.2.1 hg.2.2.1
    apply he.trans (credit_cost hr _ hb)
    have hp := band_phase_average_le hg (L := Real.log x) ha hu (hb.trans_le hw)
    linarith only [(hc t ht ht' hw).1, band_mass_lower hg (triangleScale (Real.log x) t), hp]
  intro t ht ht' hs
  have ha := triangle_scale_le hl ht'
  exact optimal_comparison (by linarith only [hl]) ht hs (hc t ht ht' ha).2

/-- Under RH the optimal sinc bound holds through log height 22.
Use one 4096-point block for the 480 certified pairs above the million cutoff. -/
theorem psi_sinc_optimal_to22 (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x)
    (hu : Real.log x ≤ 22) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ sincLogBound psiSincOptimal (Real.log x) := by
  rcases le_total x 1000000 with h | h
  · exact psi_sinc_optimal_million hx h
  have hl : 13.815 ≤ Real.log x := by linarith only [(sinc_log_range h).1]
  obtain ⟨g, hg⟩ := low_triangle_band
  obtain ⟨r, hr, hc⟩ := optimal_credit hl hu
  apply optimal_of_band hRH h hg (by linarith only [hl]) (by linarith only [hu]) hr
  intro t ht ht' ha
  exact ⟨by linarith only [(hc t ht ht' ha).1], (hc t ht ht' ha).2⟩

/-- The first larger grid suffices to extend the optimal comparison to log 43.
Only the mass, curvature and phase data on the indicated interval are assumed. -/
theorem psi_sinc_optimal_of_first_grid (hRH : RiemannHypothesis) {g : Fin 3500 → ℝ}
    (hg : BandData g 21 200 6.612 1.25 15373000) {x : ℝ} (hx : 101 ≤ x) (hu : Real.log x ≤ 43) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ sincLogBound psiSincOptimal (Real.log x) := by
  rcases le_total (Real.log x) 22 with h | h
  · exact psi_sinc_optimal_to22 hRH hx h
  rcases le_total x 1000000 with hm | hm
  · exact psi_sinc_optimal_million hx hm
  apply
    optimal_of_band (r := 5) hRH hm hg (by linarith only [h]) (by linarith only [hu])
      (by norm_num only)
  intro t ht ht' _
  have he :=
    exp_cube_from (L := Real.log x) (k := 5) 11 (by norm_num only)
      (by
        norm_num only; exact h)
      (by norm_num only) (by norm_num only)
  have hs :=
    optimal_scale (d := 0.00021) (by norm_num only) h ht' (by norm_num only) (by norm_num only)
      (by norm_num only) he
  have hpos : 0 ≤ triangleScale (Real.log x) t :=
    div_nonneg (by linarith only [ht]) (mul_pos (mul_pos two_pos Real.pi_pos) (Real.exp_pos _)).le
  constructor
  · linarith only [pow_le_pow_left₀ hpos hs 2]
  · have hl : 13 ≤ Real.log x := by linarith only [h]
    linarith only [hu, loss_le hl ht' (by norm_num only) he, Real.pi_gt_d2]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
