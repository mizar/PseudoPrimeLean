/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleTangent
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincLogComparison

/-! # Exponential losses and the triangular comparison -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For A ≥ 6 the ratio exp(L/2)/L³ is increasing. Apply the exponential
tangent at (L-A)/6 and cube it to propagate a lower bound at A. -/
private theorem exp_dominates_cube {A L k : ℝ} (ha : 6 ≤ A) (hl : A ≤ L) (hk : 0 ≤ k)
    (he : k * A ^ 3 ≤ Real.exp (A / 2)) : k * L ^ 3 ≤ Real.exp (L / 2) := by
  have ha₀ : 0 < A := by linarith only [ha]
  have hb : L ≤ A * Real.exp ((L - A) / 6) := by
    have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((L - A) / 6)) ha₀.le
    linarith only [hm, mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hl)]
  have hc := pow_le_pow_left₀ (ha₀.le.trans hl) hb 3
  rw [mul_pow, ← Real.exp_natCast_mul] at hc
  apply (mul_le_mul_of_nonneg_left hc hk).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans
  rw [← Real.exp_add,
    show A / 2 + ((3 : ℕ) : ℝ) * ((L - A) / 6) = L / 2
      by
      norm_num only [Nat.cast_ofNat]
      ring]

/-- Convert an integer lower bound at half the anchor into a bound
on the entire right half-line. -/
private theorem exp_cube_from {L k : ℝ} (n : ℕ) (hn : 6 ≤ 2 * (n : ℝ)) (hl : 2 * (n : ℝ) ≤ L)
    (hk : 0 ≤ k) (he : k * (2 * (n : ℝ)) ^ 3 ≤ 2.7 ^ n) : k * L ^ 3 ≤ Real.exp (L / 2) := by
  apply exp_dominates_cube hn hl hk
  have h :=
    pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 2.7)
      (show 2.7 ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) n
  rw [← Real.exp_natCast_mul, mul_one] at h
  rw [show 2 * (n : ℝ) / 2 = n by ring]
  exact he.trans h

/-- After scaling by 8π and exp(L/2), both smoothing losses and the
elementary remainder are covered by half a cubic for L ≥ 13. -/
private theorem scaled_loss {L t : ℝ} (hl : 13 ≤ L) (hu : t + 2 ≤ L) :
    8 * Real.pi * triangleLoss L (triangleScale L t) * Real.exp (L / 2) ≤ L ^ 3 / 2 := by
  have hp : 0 ≤ L := by linarith only [hl]
  have hπ := Real.pi_pos
  have he := Real.exp_pos (L / 2)
  have ha : triangleScale L t * Real.exp (L / 2) ≤ L / 2 := by
    unfold triangleScale
    rw [← div_div, div_mul_cancel₀ _ he.ne']
    apply (div_le_iff₀ (mul_pos two_pos hπ)).mpr
    linarith only [hu, mul_le_mul_of_nonneg_right Real.pi_gt_three.le hp]
  have heq :
    8 * Real.pi * triangleLoss L (triangleScale L t) * Real.exp (L / 2) =
      triangleScale L t * Real.exp (L / 2) * (4.04 * L + 0.51 * L ^ 2) + 16 * Real.pi := by
    unfold triangleLoss
    rw [mul_add, mul_add, show (8 : ℝ) * Real.pi = 4 * (2 * Real.pi) by ring, mul_assoc 4,
      mul_div_cancel₀ _ (mul_pos two_pos hπ).ne',
      show (4 : ℝ) * (2 * Real.pi) = 8 * Real.pi by ring,
      mul_div_cancel₀ _ (mul_pos (by norm_num only : (0 : ℝ) < 8) hπ).ne', add_mul,
      mul_assoc (8 * Real.pi) (2 / Real.exp (L / 2)), div_mul_cancel₀ _ he.ne']
    ring
  rw [heq]
  have hm :=
    mul_le_mul_of_nonneg_right ha
      (show 0 ≤ 4.04 * L + 0.51 * L ^ 2 by linarith only [hp, sq_nonneg L])
  linarith only [hm, mul_le_mul_of_nonneg_right hl (sq_nonneg L), mul_le_mul_of_nonneg_right hl hp,
    hl, Real.pi_lt_four]

/-- Divide the cubic bound by the exponential lower bound, preserving
the factor 8π used for the main term comparison. -/
private theorem loss_le {L t k : ℝ} (hl : 13 ≤ L) (hu : t + 2 ≤ L) (hk : 0 < k)
    (he : k * L ^ 3 ≤ Real.exp (L / 2)) :
    8 * Real.pi * triangleLoss L (triangleScale L t) ≤ 1 / (2 * k) := by
  apply (le_div_iff₀ (mul_pos two_pos hk)).mpr
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (L / 2))).mp
  linarith only [mul_le_mul_of_nonneg_right (scaled_loss hl hu) hk.le, he]

/-- The phase credit in the three log ranges. Above 760 the proof
uses only the absolutely convergent reciprocal sum. -/
@[expose]
noncomputable def triangleCredit (L : ℝ) : ℝ :=
  if L < 20 then 1.90 else if L ≤ 760 then 2.12 else 0

/-- The three affine estimates and the corresponding exponential bounds
absorb the loss. In the last range the scaled loss is at most 1/60,
strictly below the 0.019 saving from the decreasing tangent. -/
private theorem scaled_comparison {L t : ℝ} (hl : 13.815 ≤ L) (ht : 10 ≤ t) (hu : t + 2 ≤ L)
    (hs : t + 2 * Real.log (3 * t) = L + 3.423658) :
    t ^ 2 + 4 * t + 4 * 1.114441474759 - L * (L - 4 * Real.log L + 6.649) +
        8 * Real.pi * triangleLoss L (triangleScale L t) ≤
      8 * Real.pi * triangleCredit L := by
  have hp : 13 ≤ L := by linarith only [hl]
  unfold triangleCredit
  split_ifs with h h'
  · have he :=
      exp_cube_from (L := L) (k := 1 / 8) 6 (by norm_num only)
        (by
          norm_num only [Nat.cast_ofNat]; linarith only [hl])
        (by norm_num only) (by norm_num only)
    linarith only [triangle_gap_low hp ht hs h.le, loss_le hp hu (by norm_num only) he,
      Real.pi_gt_three]
  · have he :=
      exp_cube_from (L := L) (k := 1) 10 (by norm_num only)
        (by
          norm_num only [Nat.cast_ofNat]; linarith only [h])
        zero_le_one (by norm_num only)
    linarith only [triangle_gap_middle hp ht hs h', loss_le hp hu one_pos he, Real.pi_gt_d2]
  · have he :=
      exp_cube_from (L := L) (k := 30) 30 (by norm_num only)
        (by
          norm_num only [Nat.cast_ofNat]; linarith only [h'])
        (by norm_num only) (by norm_num only)
    linarith only [triangle_gap_high (le_of_not_ge h') ht hs, loss_le hp hu (by norm_num only) he]

/-- For every stationary width above log height 13.815 the triangular
main term and its exponential loss, less the prescribed phase credit,
meet the 6.649 target even before using the finite-cutoff saving. -/
theorem triangle_comparison {L t : ℝ} (hl : 13.815 ≤ L) (ht : 10 ≤ t) (hu : t + 2 ≤ L)
    (hs : t + 2 * Real.log (3 * t) = L + 3.423658) :
    triangleMain t + triangleLoss L (triangleScale L t) - triangleCredit L ≤
      sincLogBound 6.649 L := by
  have hπ : 0 < 8 * Real.pi := mul_pos (by norm_num only) Real.pi_pos
  unfold triangleMain sincLogBound
  apply (le_div_iff₀ hπ).mpr
  rw [sub_mul, add_mul, show (8 : ℝ) * Real.pi = 2 * Real.pi * 4 by ring, ← mul_assoc,
    div_mul_cancel₀ _ (mul_pos two_pos Real.pi_pos).ne']
  linarith only [scaled_comparison hl ht hu hs]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
