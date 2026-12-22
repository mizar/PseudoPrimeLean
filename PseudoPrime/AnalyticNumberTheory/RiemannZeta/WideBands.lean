/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideComparison
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideComparison
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleTangent
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrianglePhase

/-! # Logarithmic comparison with a smaller high-frequency sum -/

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

/-- The trial width 0.9846 L and the tangent at 780 give a scaled
gap at most 38 for the upper logarithmic range. -/
private theorem gap_at_780 {L t : ℝ} (hl : 780 ≤ L) (ht : 10 ≤ t)
    (hs : t + 2 * Real.log (3 * t) = L + 3.423658) :
    t ^ 2 + 4 * t + 4 * 1.114441474759 - L * (L - 4 * Real.log L + 6.598) ≤ 38 := by
  have hw :=
    Analysis.rationalLogIntervalCheck_sound (N := 29538 / 10000) (j := 2) (n := 24) (lo :=
      1083092 / 1000000) (hi := 2) (by decide +kernel)
  have ha :=
    Analysis.rationalLogIntervalCheck_sound (N := 780) (j := 10) (n := 24) (lo := 1) (hi :=
      6659294 / 1000000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_one] at hw ha
  have hc : 1.711829 - Real.log (3 * 0.9846) ≤ 0.62874 := by
    rw [show (3 : ℝ) * 0.9846 = 29538 / 10000 by norm_num only]
    linarith only [hw.1]
  have h :=
    gap_majorant (by linarith only [hl]) ht hs (by norm_num only) hc (by norm_num only)
      (by norm_num only : (13 : ℝ) ≤ 780)
      (show Real.log 780 - 0.62874 ≤ 6.03056 by linarith only [ha.2])
  linarith only [hl, h]

/-- The phase credit in the four log ranges. Above 1200 the proof
uses only the absolutely convergent reciprocal sum. -/
@[expose]
noncomputable def bandCredit (L : ℝ) : ℝ :=
  if L < 20 then 1.9 else if L ≤ 1200 then (if L ≤ 780 then 2.57 else 1.54) else 0

/-- The four affine estimates and the corresponding exponential bounds
absorb the loss. In the last range the scaled loss is at most 1/60,
strictly below the 2-unit saving from the decreasing tangent. -/
private theorem band_scaled_comparison {L t : ℝ} (hl : 13.815 ≤ L) (ht : 10 ≤ t) (hu : t + 2 ≤ L)
    (hs : t + 2 * Real.log (3 * t) = L + 3.423658) :
    t ^ 2 + 4 * t + 4 * 1.114441474759 - L * (L - 4 * Real.log L + 6.598) +
        8 * Real.pi * triangleLoss L (triangleScale L t) ≤
      8 * Real.pi * bandCredit L := by
  have hp : 13 ≤ L := by linarith only [hl]
  unfold bandCredit
  split_ifs with h h' h''
  · have he :=
      exp_cube_from (L := L) (k := 1 / 8) 6 (by norm_num only)
        (by
          norm_num only [Nat.cast_ofNat]; linarith only [hl])
        (by norm_num only) (by norm_num only)
    linarith only [triangle_gap_low hp ht hs h.le, h, loss_le hp hu (by norm_num only) he,
      Real.pi_gt_three]
  · have he :=
      exp_cube_from (L := L) (k := 1) 10 (by norm_num only)
        (by
          norm_num only [Nat.cast_ofNat]; linarith only [h])
        zero_le_one (by norm_num only)
    linarith only [gap_at_280 hp ht hs, loss_le hp hu one_pos he, Real.pi_gt_d2]
  · have he :=
      exp_cube_from (L := L) (k := 30) 30 (by norm_num only)
        (by
          norm_num only; linarith only [h''])
        (by norm_num only) (by norm_num only)
    linarith only [gap_at_780 (le_of_not_ge h'') ht hs, loss_le hp hu (by norm_num only) he,
      Real.pi_gt_d2]
  · have he :=
      exp_cube_from (L := L) (k := 30) 30 (by norm_num only)
        (by
          norm_num only [Nat.cast_ofNat]; linarith only [h'])
        (by norm_num only) (by norm_num only)
    linarith only [gap_at_1200 (le_of_not_ge h') ht hs, loss_le hp hu (by norm_num only) he]

/-- For every stationary width above log height 13.815 the triangular
main term and its exponential loss, less the prescribed phase credit,
meet the 6.598 target even before using the finite-cutoff saving. -/
theorem band_comparison {L t : ℝ} (hl : 13.815 ≤ L) (ht : 10 ≤ t) (hu : t + 2 ≤ L)
    (hs : t + 2 * Real.log (3 * t) = L + 3.423658) :
    triangleMain t + triangleLoss L (triangleScale L t) - bandCredit L ≤ sincLogBound 6.598 L := by
  have hπ : 0 < 8 * Real.pi := mul_pos (by norm_num only) Real.pi_pos
  unfold triangleMain sincLogBound
  apply (le_div_iff₀ hπ).mpr
  rw [sub_mul, add_mul, show (8 : ℝ) * Real.pi = 2 * Real.pi * 4 by ring, ← mul_assoc,
    div_mul_cancel₀ _ (mul_pos two_pos Real.pi_pos).ne']
  linarith only [band_scaled_comparison hl ht hu hs]

/-- The finite phase input consists of distinct positive critical-line
zeros, a reciprocal lower bound, a height budget and a uniform signed
phase estimate. No assertion of simplicity or completeness is required. -/
@[expose]
def BandData {n : ℕ} (g : Fin n → ℝ) (A B M P : ℝ) : Prop :=
  StrictMono g ∧
    (∀ i, 0 < g i) ∧
    (∀ i, riemannZeta (((1 / 2 : ℝ) : ℂ) + (g i : ℂ) * Complex.I) = 0) ∧
    M ≤ (∑ i, 2 / g i) ∧ (∑ i, 2 * g i) ≤ 426000 ∧ ∀ z : ℝ, A ≤ z → z ≤ B → |zeroHeadPhase g z| ≤ P

/-- Apply the quadratic lower bound to each member of the selected
set before summing. The loss is proportional to the sum of heights. -/
theorem band_mass_lower {n : ℕ} {g : Fin n → ℝ} {A B M P : ℝ} (hg : BandData g A B M P) (a : ℝ) :
    M - a ^ 2 / 36 * 426000 ≤ triangleMass g a := by
  obtain ⟨_, hp, _, hr, hh, _⟩ := hg
  apply
    (sub_le_sub hr
        (mul_le_mul_of_nonneg_left hh (div_nonneg (sq_nonneg a) (by norm_num only)))).trans
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [div_sub' (hp i).ne']
  apply div_le_div_of_nonneg_right _ (hp i).le
  linarith only [Analysis.triangleModulus_lower (a * g i)]

/-- The phase bound on the selected interval applies throughout both triangular
averages, because the displaced logarithm stays in that range. -/
theorem band_phase_average_le {n : ℕ} {g : Fin n → ℝ} {A B M P L b : ℝ} (hg : BandData g A B M P)
    (hl : A + 0.01 ≤ L) (hu : L + 0.01 ≤ B) (hb : |b| ≤ 0.0066) :
    |trianglePhaseAverage g L b| ≤ P := by
  have hw (v : ℝ) (hv : v ∈ Set.Ioc (0 : ℝ) 1) :
    ‖2 * (1 - v) * zeroHeadPhase g (L + b * v)‖ ≤ 2 * (1 - v) * P := by
    have hs := mul_le_mul hb hv.2 (le_of_lt hv.1) (by norm_num only)
    rw [← abs_of_nonneg hv.1.le] at hs
    have hd : |b * v| ≤ 0.0066 := by
      rw [abs_mul]; linarith only [hs]
    have he :=
      hg.2.2.2.2.2 (L + b * v) (by linarith only [hl, (abs_le.mp hd).1])
        (by linarith only [hu, (abs_le.mp hd).2])
    have hp := mul_nonneg two_pos.le (sub_nonneg.mpr hv.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left he hp
  have hc : Continuous (fun v : ℝ ↦ 2 * (1 - v) * P) :=
    (continuous_const.mul (continuous_const.sub continuous_id')).mul continuous_const
  have hi : (∫ v in (0 : ℝ)..1, 2 * (1 - v) * P) = P := by
    have hd (v : ℝ) : HasDerivAt (fun u ↦ (2 * u - u ^ 2) * P) (2 * (1 - v) * P) v := by
      convert (((hasDerivAt_id' v).const_mul 2).sub (hasDerivAt_pow 2 v)).mul_const P using 1
      norm_num only [Nat.cast_ofNat]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hd v) (hc.intervalIntegrable _ _)]
    ring
  rw [trianglePhaseAverage, ← Real.norm_eq_abs]
  apply le_trans _ hi.le
  exact
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Filter.Eventually.of_forall hw)
      (hc.intervalIntegrable _ _)

/-- The chosen band covers both displaced arguments. Its mass surplus
also covers the attenuation of the triangular kernel. -/
def BandInput {n : ℕ} (g : Fin n → ℝ) (L A B M P : ℝ) : Prop :=
  BandData g A B M P ∧
    A + 0.01 ≤ L ∧ L + 0.01 ≤ B ∧ bandCredit L + (if L < 20 then 0.52 else 0.003) ≤ M - P

/-- Subtract the signed average from the mass using the selected band. -/
theorem band_phase_credit {n : ℕ} {g : Fin n → ℝ} {A B M P L t b : ℝ} (hg : BandInput g L A B M P)
    (ht : t + 2 ≤ L) (hb : |b| = triangleScale L t) (ha : triangleScale L t ≤ 0.0066) :
    bandCredit L ≤ triangleMass g (triangleScale L t) - |trianglePhaseAverage g L b| := by
  have hs := band_phase_average_le hg.1 hg.2.1 hg.2.2.1 (hb.trans_le ha)
  have hm := band_mass_lower hg.1 (triangleScale L t)
  have hp := (abs_nonneg b).trans_eq hb
  have hd := hg.2.2.2
  split_ifs at hd with h
  · linarith only [hs, hm, hd, pow_le_pow_left₀ hp ha 2]
  · have hx := scale_from_twenty (le_of_not_gt h) ht
    linarith only [hs, hm, hd, pow_le_pow_left₀ hp hx 2]

/-- Through height 1200 the phase saving persists after multiplication
by exp(a/6), since this factor is at least one. -/
theorem band_cost_le {n : ℕ} {g : Fin n → ℝ} {A B M P L t b : ℝ} (hg : BandInput g L A B M P)
    (ht : t + 2 ≤ L) (hb : |b| = triangleScale L t) (ha : triangleScale L t ≤ 0.0066) :
    let a := triangleScale L t
    triangleWindowCost g L t b ≤
      t / (2 * Real.pi) * Real.exp (2 * a / 3) + Real.exp (a / 6) * (∑' ρ, triangleZeroWeight a ρ) +
          2 / Real.exp (L / 2) -
        bandCredit L := by
  have hc := band_phase_credit hg ht hb ha
  have he :=
    Real.one_le_exp (div_nonneg ((abs_nonneg b).trans_eq hb) (by norm_num only : (0 : ℝ) ≤ 6))
  have hp : 0 ≤ bandCredit L := by
    unfold bandCredit
    split_ifs <;> norm_num only
  have h := mul_le_mul he hc hp (Real.exp_pos _).le
  dsimp only [triangleWindowCost]
  linarith only [h]

/-- Under RH the stationary comparison proves the full 6.598 minimum
from a phase bound on the displaced logarithms up to 1201. The finite
range is unconditional and beyond 1200 the empty selection suffices. -/
theorem psi_6598_of_bands (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x)
    (hp :
      1000000 ≤ x →
        Real.log x ≤ 1200 → ∃ n : ℕ, ∃ g : Fin n → ℝ, ∃ A B M P, BandInput g (Real.log x) A B M P) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.598 (Real.log x)) := by
  apply le_min (psi_optimal_of_RH hRH hx)
  rcases le_total x 1000000 with hu | hu
  · exact psi_6598_million hx hu
  have hl : 13.815 ≤ Real.log x := by linarith only [(sinc_log_range hu).1]
  refine psi_triangle_of_comparison (r := bandCredit (Real.log x)) hRH triangle_log_moments hl ?_ ?_
  · intro t ht ht' a ha hs
    have he := triangle_window_of_raw hRH (triangle_raw_window hRH hu) t ht ht' ha hs
    rcases le_or_gt (Real.log x) 1200 with h | h
    · obtain ⟨n, g, A, B, M, P, hg⟩ := hp hu h
      obtain ⟨b, hb, hc⟩ := he n g hg.1.1 hg.1.2.1 hg.1.2.2.1
      exact hc.trans (band_cost_le hg ht' hb ha)
    · let g : Fin 0 → ℝ := Fin.elim0
      obtain ⟨b, _, hc⟩ := he 0 g (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
      have hz : bandCredit (Real.log x) = 0 := by
        rw [bandCredit, ite_eq_right (by linarith only [h] : ¬Real.log x < 20),
          ite_eq_right (not_le.mpr h)]
      rw [hz, sub_zero]
      exact hc.trans_eq (triangle_cost_empty g _ _ b)
  · intro t ht ht' hs
    linarith only [band_comparison hl ht ht' hs]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
