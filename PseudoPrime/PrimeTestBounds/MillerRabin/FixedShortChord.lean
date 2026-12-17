/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortCoeffConcave
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassSpan

/-! # Interpolating the corrected cutoff between certified endpoints -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem coeff_endpoint {a x : ℝ} (ha : 100 ≤ a)
    (hx : Real.exp x ≤ a ^ 2 * fixedShortCoeff a) :
    0 < fixedShortCoeff a ∧ x ≤ 2 * Real.log a + Real.log (fixedShortCoeff a) := by
  have hp : 0 < a := by linarith only [ha]
  have h := (Real.exp_pos x).trans_le hx
  have hc := pos_of_mul_pos_right h (sq_nonneg a)
  refine ⟨hc, ?_⟩
  have hl := (Real.le_log_iff_exp_le h).mpr hx
  rw [Real.log_mul (pow_ne_zero 2 hp.ne') hc.ne', Real.log_pow, Nat.cast_ofNat] at hl
  exact hl

/-- If the exponential cutoff fits the corrected term at both endpoints,
it fits the full cutoff along their chord. Use concavity twice, once for
the coefficient and once for the logarithms of the two positive factors. -/
theorem fixedShort_chord {a b x y u v : ℝ} (ha : 100 ≤ a) (hb : 100 ≤ b)
    (hx : Real.exp x ≤ a ^ 2 * fixedShortCoeff a)
    (hy : Real.exp y ≤ b ^ 2 * fixedShortCoeff b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1) :
    Real.exp (u * x + v * y) ≤ fixedShortCutoff (u * a + v * b) := by
  obtain ⟨hca, hxa⟩ := coeff_endpoint ha hx
  obtain ⟨hcb, hyb⟩ := coeff_endpoint hb hy
  have ha' : 0 < a := by linarith only [ha]
  have hb' : 0 < b := by linarith only [hb]
  have hm : 0 < u * a + v * b := by
    linarith only [mul_le_mul_of_nonneg_left ha hu, mul_le_mul_of_nonneg_left hb hv, hs]
  have hpos : 0 < u * fixedShortCoeff a + v * fixedShortCoeff b := by
    rcases hu.eq_or_lt with h | h
    · rw [← h, zero_add] at hs
      rw [← h, hs, zero_mul, zero_add, one_mul]
      exact hcb
    exact add_pos_of_pos_of_nonneg (mul_pos h hca) (mul_nonneg hv hcb.le)
  have hc := fixedShortCoeff_concave.2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb) hu hv hs
  have hl := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr ha') (Set.mem_Ioi.mpr hb')
    hu hv hs
  have hg := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hca) (Set.mem_Ioi.mpr hcb)
    hu hv hs
  simp only [smul_eq_mul] at hc hl hg
  unfold fixedShortCutoff
  apply le_trans _ (le_max_right _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hc.trans (le_max_right _ _)) (sq_nonneg _))
  rw [← Real.le_log_iff_exp_le (mul_pos (sq_pos_of_pos hm) hpos),
    Real.log_mul (pow_ne_zero 2 hm.ne') hpos.ne', Real.log_pow, Nat.cast_ofNat]
  linarith only [hl, hg, mul_le_mul_of_nonneg_left hxa hu, mul_le_mul_of_nonneg_left hyb hv]

end PseudoPrime.PrimeTestBounds.MillerRabin
