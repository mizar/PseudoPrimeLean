/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincPsiBound
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.PsiEnvelopeLow
import PseudoPrime.Analysis.PreciseLogBounds
import PseudoPrime.Analysis.NumericalLogBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiPiecewiseMillion

/-! # The optimal uniform Lee–Nosal saving for psi above 101 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The left-limit saving forced by the jump of psi at 223. Subtract the
normalized error just before that prime from the Lee–Nosal coefficient. -/
@[expose]
noncomputable def psiOptimalMargin : ℝ :=
  leeNosalPsiLog (Real.log 223) - (223 - Chebyshev.psi 222) / Real.sqrt 223

/-- Evaluate the prime-power sum through 222 by taking the logarithm of
the least common multiple. The narrow interval controls the left limit. -/
private theorem psi222_bounds :
    211.4977149585307 ≤ Chebyshev.psi 222 ∧ Chebyshev.psi 222 ≤ 211.4977149585311 := by
  have h := Chebyshev.psi_eq_log_lcmUpto 222
  norm_num only [Nat.cast_ofNat] at h
  rw [h]
  have ht :=
    Analysis.rational_precise_log_check_sound (N := (Nat.lcmUpto 222 : ℚ)) (j := 305) (n := 18)
      (lo := 2114977149585307 / 10000000000000) (hi := 2114977149585311 / 10000000000000)
      (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_natCast] at ht
  constructor <;> linarith only [ht.1, ht.2]

/-- Bound log 223 by the reduced logarithm series for the two endpoint comparisons. -/
private theorem log223_bounds :
    5.4071717714601 ≤ Real.log 223 ∧ Real.log 223 ≤ 5.40717177146014 := by
  have h :=
    Analysis.rational_precise_log_check_sound (N := 223) (j := 8) (n := 18) (lo :=
      54071717714601 / 10000000000000) (hi := 540717177146014 / 100000000000000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div] at h
  constructor <;> linarith only [h.1, h.2]

/-- Bracket the iterated logarithm by evaluating both ends of the first interval. -/
private theorem loglog223_bounds :
    1.68772617824371 ≤ Real.log (Real.log 223) ∧ Real.log (Real.log 223) ≤ 1.68772617824374 := by
  have ha :=
    Analysis.rational_precise_log_check_sound (N := 54071717714601 / 10000000000000) (j := 2) (n :=
      32) (lo := 168772617824371 / 100000000000000) (hi := 2) (by decide +kernel)
  have hb :=
    Analysis.rational_precise_log_check_sound (N := 540717177146014 / 100000000000000) (j := 2)
      (n := 32) (lo := 1) (hi := 168772617824374 / 100000000000000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_one] at ha hb
  have hl := Real.log_le_log (by norm_num only) log223_bounds.1
  have hu := Real.log_le_log (by linarith only [log223_bounds.1]) log223_bounds.2
  constructor <;> linarith only [ha.1, hb.2, hl, hu]

/-- Multiply the logarithm enclosures and use the twenty-digit pi bounds
to enclose the Lee–Nosal coefficient at the limiting prime. -/
private theorem lee223_bounds :
    0.8002183698983 ≤ leeNosalPsiLog (Real.log 223) ∧
      leeNosalPsiLog (Real.log 223) ≤ 0.8002183698984 := by
  obtain ⟨hl, hu⟩ := log223_bounds
  obtain ⟨ha, hb⟩ := loglog223_bounds
  have hp : 0 < 8 * Real.pi := mul_pos (by norm_num only) Real.pi_pos
  unfold leeNosalPsiLog
  constructor
  · apply (le_div_iff₀ hp).mpr
    have h := mul_le_mul hl (sub_le_sub hl hb) (by norm_num only) (by linarith only [hl])
    linarith only [h, Real.pi_lt_d20]
  · apply (div_le_iff₀ hp).mpr
    have h := mul_le_mul hu (sub_le_sub hu ha) (by linarith only [hl, hb]) (by norm_num only)
    linarith only [h, Real.pi_gt_d20]

/-- The endpoint arithmetic sum, the logarithms and the square root enclose
the optimal uniform saving to within two trillionths. -/
theorem psiOptimalMargin_bounds :
    0.029968392493 < psiOptimalMargin ∧ psiOptimalMargin < 0.029968392495 := by
  have hs : 0 < Real.sqrt 223 := Real.sqrt_pos.mpr (by norm_num only)
  have ha : 14.9331845230680 ≤ Real.sqrt 223 := by exact Real.le_sqrt_of_sq_le (by norm_num only)
  have hb : Real.sqrt 223 ≤ 14.9331845230681 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩
  have hl : 0.7702499774043 ≤ (223 - Chebyshev.psi 222) / Real.sqrt 223 := by
    apply (le_div_iff₀ hs).mpr
    linarith only [hb, psi222_bounds.2]
  have hu : (223 - Chebyshev.psi 222) / Real.sqrt 223 ≤ 0.7702499774045 := by
    apply (div_le_iff₀ hs).mpr
    linarith only [ha, psi222_bounds.1]
  unfold psiOptimalMargin
  constructor <;> linarith only [lee223_bounds.1, lee223_bounds.2, hl, hu]

/-- No prime power occurs at 221 or 222. Evaluate both possible floors
by their least common multiples, keeping the jump at 223 out of the cell. -/
private theorem psi_flat_223 {x : ℝ} (hl : 221 ≤ x) (hu : x < 223) :
    Chebyshev.psi x = Chebyshev.psi 222 := by
  have ha : 221 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hl)
  have hb : ⌊x⌋₊ < 223 := (Nat.floor_lt (by linarith only [hl])).mpr (by exact_mod_cast hu)
  rw [Chebyshev.psi_eq_psi_coe_floor]
  have he : ⌊x⌋₊ = 221 ∨ ⌊x⌋₊ = 222 := by
    rcases ha.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (le_antisymm (Nat.le_of_lt_succ hb) h)
  rcases he with h | h
  · rw [h, Chebyshev.psi_eq_log_lcmUpto, show Nat.lcmUpto 221 = Nat.lcmUpto 222 by decide +kernel, ←
      Chebyshev.psi_eq_log_lcmUpto]
    norm_num only [Nat.cast_ofNat]
  · rw [h, Nat.cast_ofNat]

/-- The change in the Lee–Nosal coefficient on [221,223] is at most
one thirtieth of the distance to 223. Bound the log difference by its tangent. -/
private theorem lee223_change {x : ℝ} (hl : 221 ≤ x) (hu : x ≤ 223) :
    leeNosalPsiLog (Real.log 223) - leeNosalPsiLog (Real.log x) ≤ (223 - x) / 30 := by
  have hx : 0 < x := by linarith only [hl]
  have hd := Real.log_le_sub_one_of_pos (div_pos (by norm_num only : (0 : ℝ) < 223) hx)
  rw [Real.log_div (by norm_num only) hx.ne', div_sub_one hx.ne'] at hd
  have he := hd.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hu) (by norm_num only) hl)
  have hp : 1 ≤ Real.log x := by linarith only [log223_bounds.1, he, hl]
  have hm := Real.log_le_log hx hu
  have ha :=
    mul_le_mul hm (Real.log_le_log (by linarith only [hp]) hm) (Real.log_nonneg hp)
      (by linarith only [hm, hp])
  have hb :=
    mul_le_mul_of_nonneg_left
      (show Real.log 223 + Real.log x ≤ 12 by linarith only [hm, log223_bounds.2])
      (sub_nonneg.mpr hm)
  unfold leeNosalPsiLog
  rw [← sub_div, div_le_iff₀ (mul_pos (by norm_num only) Real.pi_pos)]
  linarith only [ha, hb, he, hu, mul_le_mul_of_nonneg_left Real.pi_gt_three.le (sub_nonneg.mpr hu)]

/-- The normalized deficit grows at least as fast as the square root
on the final cell. This dominates the change in the logarithmic coefficient. -/
private theorem deficit223_change {x : ℝ} (hl : 221 ≤ x) (hu : x ≤ 223) :
    (x - Chebyshev.psi 222) / Real.sqrt x + (223 - x) / 30 ≤
      (223 - Chebyshev.psi 222) / Real.sqrt 223 := by
  have hx : 0 < x := by linarith only [hl]
  have hs := Real.sqrt_le_sqrt hu
  have he : Real.sqrt 223 ≤ 15 := Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩
  have ha :=
    mul_le_mul_of_nonneg_left (show Real.sqrt 223 + Real.sqrt x ≤ 30 by linarith only [he, hs])
      (sub_nonneg.mpr hs)
  have hb :=
    div_le_div_of_nonneg_left (show 0 ≤ Chebyshev.psi 222 by linarith only [psi222_bounds.1])
      (Real.sqrt_pos.mpr hx) hs
  have hdiv {y : ℝ} (hy : 0 < y) : y / Real.sqrt y = Real.sqrt y := by
    exact (div_eq_iff (Real.sqrt_pos.mpr hy).ne').mpr (Real.mul_self_sqrt hy.le).symm
  rw [sub_div, sub_div 223 (Chebyshev.psi 222), hdiv hx, hdiv (by norm_num only : (0 : ℝ) < 223)]
  linarith only [ha, hb, Real.sq_sqrt hx.le, Real.sq_sqrt (by norm_num only : (0 : ℝ) ≤ 223)]

/-- On the cell immediately before 223 the limiting coefficient is valid,
since the normalized deficit increases faster than the envelope. -/
theorem psi_optimal_near223 {x : ℝ} (hl : 221 ≤ x) (hu : x < 223) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ leeNosalPsiLog (Real.log x) - psiOptimalMargin := by
  rw [psi_flat_223 hl hu, abs_sub_comm,
    abs_of_nonneg (show 0 ≤ x - Chebyshev.psi 222 by linarith only [hl, psi222_bounds.2])]
  unfold psiOptimalMargin
  linarith only [lee223_change hl hu.le, deficit223_change hl hu.le]

/-- Any constant saving valid above 101 is bounded by the left limit
at 223. On the open cell the prime sum is fixed, so continuity applies
to the logarithms and square root even though psi jumps at the endpoint. -/
theorem le_psiOptimalMargin {d : ℝ}
    (h : ∀ x : ℝ, 101 ≤ x → |Chebyshev.psi x - x| / Real.sqrt x ≤ leeNosalPsiLog (Real.log x) - d) :
    d ≤ psiOptimalMargin := by
  let f := fun x : ℝ ↦ leeNosalPsiLog (Real.log x) - (x - Chebyshev.psi 222) / Real.sqrt x
  have hp : (0 : ℝ) < 223 := by norm_num only
  have hlog := Real.continuousAt_log hp.ne'
  have hll := hlog.log (show Real.log 223 ≠ 0 by linarith only [log223_bounds.1])
  have hf : ContinuousAt f 223 :=
    ((hlog.mul (hlog.sub hll)).div_const _).sub
      ((continuousAt_id.sub continuousAt_const).div Real.continuous_sqrt.continuousAt
        (Real.sqrt_pos.mpr hp).ne')
  apply ge_of_tendsto (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (223 : ℝ))))
  apply Filter.Eventually.mono (Ioo_mem_nhdsLT (show (221 : ℝ) < 223 by norm_num only))
  intro x hx
  have he := h x (by linarith only [hx.1])
  rw [psi_flat_223 hx.1.le hx.2, abs_sub_comm,
    abs_of_nonneg (show 0 ≤ x - Chebyshev.psi 222 by linarith only [hx.1, psi222_bounds.2])] at he
  dsimp only [f]
  linarith only [he]

/-- Up to one million the sharp Lee–Nosal saving is unconditional.
Use the stronger 0.03 saving outside the exceptional cell. -/
theorem psi_optimal_million {x : ℝ} (hl : 101 ≤ x) (hu : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ leeNosalPsiLog (Real.log x) - psiOptimalMargin := by
  by_cases h : 221 ≤ x ∧ x < 223
  · exact psi_optimal_near223 h.1 h.2
  have hx : 0 < x := by linarith only [hl]
  have hm : JointChebyshev.psiThree x := by
    rcases lt_or_ge x 1423 with ha | ha
    · apply JointChebyshev.psi_three_low hl ha
      rcases lt_or_ge x 221 with hb | hb
      · exact Or.inl hb
      · exact Or.inr (le_of_not_gt (fun hc ↦ h ⟨hb, hc⟩))
    apply JointChebyshev.psi_three_of_81 (by linarith only [ha])
    have he := Arithmetic.psi_normalized_1423_million ha hu
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hx)).mp (he.trans (by norm_num only))
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hx)).mpr
  rw [mul_comm _ (Real.sqrt x)]
  exact
    hm.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (by linarith only [psiOptimalMargin_bounds.2]) _)
        (Real.sqrt_nonneg x))

/-- Under RH the sharp Lee–Nosal saving holds for every real x ≥ 101.
The large-x sinc estimates leave more slack than the finite limiting cell. -/
theorem psi_optimal_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ leeNosalPsiLog (Real.log x) - psiOptimalMargin := by
  rcases le_total x 1000000 with ha | ha
  · exact psi_optimal_million hx ha
  rcases le_total (Real.log x) 15 with hl | hl
  · linarith only [psi_margin_early hRH ha (by linarith only [hl]), psiOptimalMargin_bounds.2]
  · linarith only [psi_margin_from15 hRH ha hl, psiOptimalMargin_bounds.2]

/-- Up to one million the 7.8 coefficient follows from Lee–Nosal
for log x ≤ 12. Above that point the constant bound 4/5 suffices. -/
theorem psi_78_million {x : ℝ} (hx : 101 ≤ x) (hu : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ sincLogBound 7.8 (Real.log x) := by
  have hp := Real.log_pos (by linarith only [hx] : 1 < x)
  have hπ := mul_pos (by norm_num only : (0 : ℝ) < 8) Real.pi_pos
  rcases le_total (Real.log x) 12 with h | h
  · have he :=
      Analysis.rationalLogIntervalCheck_sound (N := 12) (j := 4) (n := 16) (lo := 0) (hi := 5 / 2)
        (by decide +kernel)
    norm_num only [Rat.cast_ofNat, Rat.cast_zero, Rat.cast_div] at he
    apply (psi_optimal_million hx hu).trans
    have hm : 0 ≤ psiOptimalMargin := by linarith only [psiOptimalMargin_bounds.1]
    apply (sub_le_self _ hm).trans
    unfold leeNosalPsiLog sincLogBound
    apply div_le_div_of_nonneg_right _ hπ.le
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.log_le_log hp h, he.2]) hp.le
  have hlog :=
    Analysis.rationalLogIntervalCheck_sound (N := 1000000) (j := 20) (n := 12) (lo := 0) (hi := 14)
      (by decide +kernel)
  have ha :=
    Analysis.rationalLogIntervalCheck_sound (N := 1423) (j := 11) (n := 16) (lo := 0) (hi := 8)
      (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_zero] at hlog ha
  have ht : 1423 ≤ x :=
    (Real.log_le_log_iff (by norm_num only) (by linarith only [hx])).mp (by linarith only [ha.2, h])
  have hb := Real.log_le_log hp ((Real.log_le_log (by linarith only [hx]) hu).trans hlog.2)
  have hc : 8 ≤ Real.log x - 4 * Real.log (Real.log x) + 7.8 := by
    linarith only [h, hb, Analysis.log_fourteen_le]
  apply (Arithmetic.psi_normalized_1423_million ht hu).trans
  apply (le_div_iff₀ hπ).mpr
  linarith only [mul_le_mul h hc (by norm_num only) hp.le, Real.pi_lt_four]

/-- On x ≥ 10^6 the paired ordinates cover the maximum of the 7.8 gap.
After log height 66 the absolute reciprocal estimate suffices. -/
theorem psi_78_high (hRH : RiemannHypothesis) {x : ℝ} (hx : 1000000 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ sincLogBound 7.8 (Real.log x) := by
  have hl := (sinc_log_range hx).1
  rcases le_or_gt (Real.log x) (157 / 10) with h | h
  · linarith only [psi_sinc_early hRH hx h, sinc_gap_78_early hl h]
  rcases le_total (Real.log x) 66 with hu | hu
  · have he := psi_sinc_paired hRH hx h hu
    rcases le_total (Real.log x) 18 with ha | ha
    · linarith only [he, sinc_gap_78_low hl ha]
    · linarith only [he, sinc_gap_78 ha]
  · linarith only [psi_sinc_high hRH hx (by linarith only [hu]), sinc_gap_78_from66 hu]

/-- Under RH the normalized psi error above 101 satisfies both the
optimal Lee–Nosal saving and the 7.8 logarithmic bound. Use the finite
certificate through one million and paired sinc estimates thereafter. -/
theorem psi_sinc_78_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 7.8 (Real.log x)) := by
  apply le_min (psi_optimal_of_RH hRH hx)
  rcases le_total x 1000000 with hu | hu
  · exact psi_78_million hx hu
  · exact psi_78_high hRH hu

/-- For every x ≥ 101 the improved minimum is strictly below the
original sinc bound, since both branches decrease strictly. -/
theorem psi_78_lt_sinc {x : ℝ} (hx : 101 ≤ x) :
    min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 7.8 (Real.log x)) <
      min (leeNosalPsiLog (Real.log x) - 299 / 10000) (sincLogBound (81 / 10) (Real.log x)) := by
  apply lt_min
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith only [psiOptimalMargin_bounds.1])
  · apply lt_of_le_of_lt (min_le_right _ _)
    unfold sincLogBound
    apply div_lt_div_of_pos_right _ (mul_pos (by norm_num only) Real.pi_pos)
    exact mul_lt_mul_of_pos_left (by linarith only) (Real.log_pos (by linarith only [hx] : 1 < x))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
