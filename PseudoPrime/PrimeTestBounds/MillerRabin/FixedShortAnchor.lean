/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGridMass
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTransfer
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.Prefix179871
import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.Analysis.NumericalLogBounds

/-! # The direct prefix and the lower endpoint at log height 12.1 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Taylor enclosures on both sides of exp(12.1) locate the split point
accurately enough for the signed lower error, including the correction. -/
private theorem anchor_exp : 179871.8 ≤ Real.exp 12.1 ∧ Real.exp 12.1 ≤ 179871.88 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck (1798718 / 10) 18 24 12 (121 / 10) = true by
          decide +kernel)).2
  have hu :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck (17987188 / 100) 18 24 (121 / 10) 13 = true by
          decide +kernel)).1
  simp only [Rat.cast_div, Rat.cast_ofNat] at hl hu
  rw [← Real.log_le_iff_le_exp (by norm_num only), ← Real.le_log_iff_exp_le (by norm_num only)]
  norm_num only at hl hu ⊢
  exact ⟨hl, hu⟩

/-- The fixed interval of direct summation includes precisely the positive
indices through 179871. The signed prefix uses one more as a range bound. -/
theorem anchor_floor : ⌊Real.exp 12.1⌋₊ = 179871 := by
  apply (Nat.floor_eq_iff (Real.exp_pos _).le).mpr
  rw [Nat.cast_ofNat]
  constructor <;> linarith only [anchor_exp.1, anchor_exp.2]

/-- The prefix and the real argument have identical integer cutoffs.
Remove the tick scale to enclose the numerator of the unshifted error. -/
private theorem anchor_diff :
    -8.38 ≤ Chebyshev.psi (Real.exp 12.1) - Real.exp 12.1 ∧
      Chebyshev.psi (Real.exp 12.1) - Real.exp 12.1 ≤ -5.8 := by
  have he : Chebyshev.psi (Real.exp 12.1) = Chebyshev.psi 179871 := by
    unfold Chebyshev.psi
    rw [anchor_floor, Nat.floor_ofNat]
  have ht := AnalyticNumberTheory.JointChebyshev.psi_prefix_179871
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Nat.cast_pow, Nat.cast_ofNat] at ht
  rw [he]
  exact ⟨by linarith only [ht.1, anchor_exp.2], by linarith only [ht.2, anchor_exp.1]⟩

/-- Squaring the coarse bounds 420 and 425 encloses the positive
normalizing denominator at the split point. -/
private theorem anchor_root : 420 ≤ Real.exp (12.1 / 2) ∧ Real.exp (12.1 / 2) ≤ 425 := by
  rw [Real.exp_half, Real.le_sqrt (by norm_num only) (Real.exp_pos _).le, Real.sqrt_le_iff]
  exact ⟨by linarith only [anchor_exp.1], by norm_num only, by linarith only [anchor_exp.2]⟩

/-- The normalized unshifted error at the common lower endpoint lies
strictly between -0.02 and -0.01, as needed for the low cells. -/
theorem fixedPsiError_anchor : -0.02 < fixedPsiError 12.1 ∧ fixedPsiError 12.1 < -0.01 := by
  rw [← shiftedPsiError_zero, shiftedPsiError, add_zero, lt_div_iff₀ (Real.exp_pos _),
    div_lt_iff₀ (Real.exp_pos _)]
  exact
    ⟨by linarith only [anchor_diff.1, anchor_root.1], by
      linarith only [anchor_diff.2, anchor_root.2]⟩

/-- The shifted error at the common lower endpoint lies between -0.0156
and -0.009. Retaining the signed prefix makes both bounds negative. -/
theorem correctedPsiError_anchor :
    -0.0156 ≤ correctedPsiError 12.1 ∧ correctedPsiError 12.1 ≤ -0.009 := by
  rw [← shiftedPsiError_corrected, shiftedPsiError, le_div_iff₀ (Real.exp_pos _),
    div_le_iff₀ (Real.exp_pos _)]
  exact
    ⟨by linarith only [anchor_diff.1, anchor_root.1, Analysis.log_two_mul_pi_gt], by
      linarith only [anchor_diff.2, anchor_root.2, Analysis.log_two_mul_pi_lt]⟩

/-- A sign-independent lower bound for the covered boundary term at 12.1.
Choose the smaller endpoint contribution after multiplying by the signed
kernel value x to avoid imposing positivity on any sample. -/
theorem covered_anchor_le (x : ℝ) :
    min (0.054 * x) (0.0936 * x) ≤ -(2 * correctedPsiError 12.1 * (3 * x)) := by
  rcases le_total 0 x with hx | hx
  · exact
      (min_le_left _ _).trans
        (by linarith only [mul_le_mul_of_nonneg_right correctedPsiError_anchor.2 hx])
  exact
    (min_le_right _ _).trans
      (by linarith only [mul_le_mul_of_nonpos_right correctedPsiError_anchor.1 hx])

/-- A fixed cutoff beyond the direct prefix uses the two corrected cells.
Insert the signed lower estimate at 12.1 and the exact prefix length. The
remaining strict comparison suffices for any height in the witness cell. -/
theorem fixedShort_grid_above {N m : ℕ} {z : ℤ} {t h X U p q r s L R P : ℝ} (c : ℕ → ℝ) (hh : 0 < h)
    (hc : 0 < ∑ i ∈ Finset.range N, c i ^ 2) (hRH : RiemannHypothesis) (hat : 12.1 ≤ t)
    (htb : t ≤ N * h) (hcut : CorrectedBoundary m z) (hm : 0 < m) (hlo : Real.log m ≤ t)
    (hhi : t < Real.log ((m : ℝ) + 1)) (hx : (m : ℝ) ≤ X)
    (hl :
      LogCellLower (cellSpline N h (fun k ↦ 3 * gridLag N c k)) (Real.log (2 * Real.pi)) 12.1 t p q
        L)
    (hr : LogCellLower (cellSpline N h (unknownLag N c)) (Real.log (2 * Real.pi)) t (N * h) r s R)
    (hp : P ≤ signedPairMass (gridCorrelation N h c) X 179872)
    (hmargin :
      let f := gridCorrelation N h c
               let w := cellSpline N h (unknownLag N c)
               2 * U + 3 * compactEvenGamma f <
        P + L + R + min (0.054 * f 12.1) (0.0936 * f 12.1) +
            2 * (-(z : ℝ) / 1000) * (3 * f t - w t) -
          0.049 * (|2 * p - 3 * f 12.1| + |2 * q - 3 * f t| + |2 * r - w t| + |2 * s|)) :
    SignedMassAbove U X := by
  refine
    fixedBoundary_grid c hh hc hRH le_rfl hat htb hcut hm hlo hhi hx hl hr (P := P) ?_
      (covered_anchor_le _) hmargin
  rw [anchor_floor]
  exact hp

/-- If the cutoff is in the direct prefix, use the unknown weight over
the whole remaining interval. The low-range integrated error costs 0.104,
and the signed anchor supplies the two possible boundary prices. -/
theorem fixedShort_grid_tail {N : ℕ} {h X U p q L P : ℝ} (c : ℕ → ℝ) (hh : 0 < h)
    (hc : 0 < ∑ i ∈ Finset.range N, c i ^ 2) (hRH : RiemannHypothesis) (hb : 12.1 ≤ N * h)
    (hl : LogCellLower (cellSpline N h (unknownLag N c)) 0 12.1 (N * h) p q L)
    (hp : P ≤ signedPairMass (gridCorrelation N h c) X 179872)
    (hmargin :
      let f := gridCorrelation N h c
               let w := cellSpline N h (unknownLag N c)
               2 * U + 3 * compactEvenGamma f <
        P + L + min (0.02 * w 12.1) (0.04 * w 12.1) - 0.104 * (|2 * p - w 12.1| + |2 * q|)) :
    SignedMassAbove U X := by
  let w := cellSpline N h (unknownLag N c)
  have hlog : (N : ℝ) * h ≤ Real.log (⌊Real.exp (N * h)⌋₊ + 1 : ℕ) := by
    apply (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have he :=
    hl.endpoints (integratedPsiError_plain hRH le_rfl).le (integratedPsiError_plain hRH hb).le
  rw [cellSpline_unknown_end hh, sub_zero, mul_zero, shiftedPsiError_zero 12.1] at he
  have ha : min (0.02 * w 12.1) (0.04 * w 12.1) ≤ -(2 * fixedPsiError 12.1 * w 12.1) := by
    rcases le_total 0 (w 12.1) with hx | hx
    · exact
        (min_le_left _ _).trans
          (by linarith only [mul_le_mul_of_nonneg_right fixedPsiError_anchor.2.le hx])
    exact
      (min_le_right _ _).trans
        (by linarith only [mul_le_mul_of_nonpos_right fixedPsiError_anchor.1.le hx])
  have hw :=
    signed_cell_le (gridCorrelation N h c) w X hb
      (by
        intro n ht _ _
        have h0 : 0 ≤ Real.log n := by linarith only [ht]
        have hu := cellSpline_unknown_le hh h0 N c
        split
        · exact hu.trans (min_le_left _ _)
        exact hu)
  rw [anchor_floor] at hw
  refine signedMassAbove_of_grid hh hc (Nat.succ_pos _) hlog (hmargin.trans_le ?_)
  apply le_trans _ hw
  dsimp only [w] at ha ⊢
  linarith only [hp, he, ha]

end PseudoPrime.PrimeTestBounds.MillerRabin
