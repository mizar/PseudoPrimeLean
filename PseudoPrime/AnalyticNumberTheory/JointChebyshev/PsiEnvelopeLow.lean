/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.PsiSharp223
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.MiddlePrefix
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Low psi Lee–Nosal estimate -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- The unnormalized finite Lee–Nosal estimate for psi at x. -/
def psiEnvelope (x : ℝ) : Prop :=
  |Chebyshev.psi x - x| ≤
    Real.sqrt x * (Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi))

/-- Away from the limiting cell, reserve 0.03 in the unnormalized
Lee–Nosal coefficient. The extra slack permits the exact saving at 223. -/
def psiThree (x : ℝ) : Prop :=
  |Chebyshev.psi x - x| ≤
    Real.sqrt x * (Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) - 3 / 100)

/-- The tangent at 53/10 bounds log L for positive L. Certify its intercept
by the rational Taylor interval and use log t ≤ t - 1. -/
private theorem log_tangent_53 {L : ℝ} (hL : 0 < L) :
    Real.log L ≤ 10 / 53 * L + 66771 / 100000 := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound (N := 53 / 10) (j := 3) (n := 16) (lo := 1) (hi :=
        166771 / 100000) (by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  have ht := Real.log_le_sub_one_of_pos (div_pos hL (by norm_num only : (0 : ℝ) < 53 / 10))
  rw [Real.log_div hL.ne' (by norm_num only : (53 : ℝ) / 10 ≠ 0)] at ht
  linarith only [h, ht]

/-- Transfer a lower bound y for log x and a nonnegative coefficient c to the
improved envelope by the tangent estimate and the upper bound for pi. -/
private theorem psi_three_of_lower {x y c : ℝ} (hy : 4 ≤ y) (hl : y ≤ Real.log x) (hc : 0 ≤ c)
    (hp : |Chebyshev.psi x - x| ≤ c * Real.sqrt x)
    (hnum : 8 * (31416 / 10000) * (c + 3 / 100) ≤ y * (43 / 53 * y - 66771 / 100000)) :
    psiThree x := by
  have ht := log_tangent_53 (show 0 < Real.log x by linarith only [hy, hl])
  have hg : 43 / 53 * y - 66771 / 100000 ≤ Real.log x - Real.log (Real.log x) := by
    linarith only [hl, ht]
  have hm := mul_le_mul hl hg (by linarith only [hy]) (by linarith only [hl, hy])
  have hπ :=
    mul_le_mul_of_nonneg_right (show Real.pi ≤ 31416 / 10000 by linarith only [Real.pi_lt_d4])
      (show 0 ≤ c + 3 / 100 by linarith only [hc])
  apply hp.trans
  rw [mul_comm c]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg x)
  apply le_sub_iff_add_le.mpr
  apply (le_div_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).mpr
  linarith only [hm, hπ, hnum]

/-- Apply the logarithm comparison once at the left boundary of a batch.
Every accepted cell then gives the improved psi estimate for its real inputs. -/
private theorem checkedLow {a b m u v : ℕ} {s t : Edge} (ha : 0 < a) (hb : b ≤ 1000001)
    (ht : scale * m ≤ 10000 * (primeTicks gridTicks (gridTicks 32) a).1) (hm : (4 : ℝ) ≤ m / 10000)
    (hnum :
      8 * (31416 / 10000) * ((u : ℝ) / v + 3 / 100) ≤
        (m / 10000 : ℝ) * (43 / 53 * (m / 10000 : ℝ) - 66771 / 100000))
    (extra : ℕ → ℕ) (count : ℕ) (h : batchAccepted a b extra (fun _ ↦ (u, v)) count s t = true) :
    Segment Valid psiThree s t := by
  apply accepted_segment hb _ h
  intro n x hn _ hx _ hc
  have hl :=
    (log_tick_four ha ht).trans
      (Real.log_le_log (Nat.cast_pos.mpr ha) ((Nat.cast_le.mpr hn).trans hx))
  exact psi_three_of_lower hm hl (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hc.1 hnum

/-- Additional integers after each starting cursor in the batch beginning at 101. -/
private def extra101 : ℕ → ℕ
  | 101 => 2
  | 104 => 3
  | 108 => 4
  | 113 => 7
  | 121 => 3
  | 125 => 1
  | 127 => 4
  | 132 => 5
  | 138 => 4
  | 143 => 4
  | _ => 0

/-- Replay the low cells starting at 101 and apply the sharp logarithm comparison. -/
private theorem part101 :
    Segment Valid psiThree ⟨101, 94045306083764, 94045894722428, 10316920830281, 10316920830303⟩
      ⟨148, 141661030304900, 141662420709545, 15017401196067, 15017401196098⟩ := by
  apply
    checkedLow (a := 101) (b := 148) (m := 46150) (u := 53) (v := 100) (by decide) (by decide)
      (by decide +kernel) (by norm_num only) (by norm_num only) extra101 10
  decide +kernel

/-- Additional integers after each starting cursor in the batch beginning at 148. -/
private def extra148 : ℕ → ℕ
  | 149 => 4
  | 154 => 4
  | 159 => 5
  | 165 => 4
  | 170 => 7
  | 178 => 4
  | 183 => 9
  | 193 => 5
  | 199 => 11
  | 211 => 9
  | _ => 0

/-- Replay the low cells starting at 148 and apply the sharp logarithm comparison. -/
private theorem part148 :
    Segment Valid psiThree ⟨148, 141661030304900, 141662420709545, 15017401196067, 15017401196098⟩
      ⟨221, 211497687902277, 211500222870905, 17582350553525, 17582350553560⟩ := by
  apply
    checkedLow (a := 148) (b := 221) (m := 49972) (u := 402) (v := 625) (by decide) (by decide)
      (by decide +kernel) (by norm_num only) (by norm_num only) extra148 11
  decide +kernel

/-- The four cells from 223 to 252 have widths 5, 6, 7 and 11. -/
private def extra223 : ℕ → ℕ
  | 223 => 4
  | 228 => 5
  | 234 => 6
  | 241 => 10
  | _ => 0

/-- Include the jump at 223 in the first cell and stop just before 252. -/
private theorem part223 :
    Segment Valid psiThree ⟨223, 211497687902277, 211500222870905, 17582350553525, 17582350553560⟩
      ⟨252, 250799892890362, 250802792068729, 18680962842192, 18680962842229⟩ := by
  apply
    checkedLow (a := 223) (b := 252) (m := 54071) (u := 191) (v := 250) (by decide) (by decide)
      (by decide +kernel) (by norm_num only) (by norm_num only) extra223 4
  decide +kernel

/-- At and above 252 the improved coefficient exceeds 81/100. Apply the
logarithm comparison with the fixed lower tick at 252 to any such psi bound. -/
theorem psi_three_of_81 {x : ℝ} (hx : 252 ≤ x)
    (hp : |Chebyshev.psi x - x| ≤ (81 / 100 : ℝ) * Real.sqrt x) : psiThree x := by
  have he := log_tick_four (n := 252) (m := 55294) (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at he
  exact
    psi_three_of_lower (by norm_num only) (he.trans (Real.log_le_log (by norm_num only) hx))
      (by norm_num only) hp (by norm_num only)

/-- Weaken the 0.03 saving away from the exceptional cell to the uniform 0.0299. -/
theorem psiThree.margin {x : ℝ} (h : psiThree x) : psiMargin x := by
  exact
    h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (by norm_num only) _) (Real.sqrt_nonneg x))

/-- The 81/100 certificate above 252 also implies the uniform finite margin. -/
theorem psi_margin_of_81 {x : ℝ} (hx : 252 ≤ x)
    (hp : |Chebyshev.psi x - x| ≤ (81 / 100 : ℝ) * Real.sqrt x) : psiMargin x := by
  exact (psi_three_of_81 hx hp).margin

/-- Outside [221,223), replay the three ordinary batches below 252 and
use the middle prefix thereafter to reserve 0.03 up to 1423. -/
theorem psi_three_low {x : ℝ} (hl : 101 ≤ x) (hr : x < 1423) (ho : x < 221 ∨ 223 ≤ x) :
    psiThree x := by
  obtain ⟨hs, h⟩ := segment_comp part101 part148 low_prefix.1
  rcases ho with ha | ha
  · exact h x hl ha
  rcases lt_or_ge x 252 with hc | hc
  · exact (part223 (advance_to_223 hs)).2 x ha hc
  exact psi_three_of_81 hc (middle_prefix.2 x hl hr)

/-- The 25 ordinary cells, the polynomial near 223 and the existing middle
prefix give the sharp psi envelope on [101,1423). -/
theorem psi_margin_low {x : ℝ} (hl : 101 ≤ x) (hr : x < 1423) : psiMargin x := by
  obtain ⟨hs, h⟩ := segment_comp part101 part148 low_prefix.1
  rcases lt_or_ge x 221 with ha | ha
  · exact (h x hl ha).margin
  rcases lt_or_ge x 223 with hb | hb
  · exact psi_margin_near_223 ha hb hs
  rcases lt_or_ge x 252 with hc | hc
  · exact ((part223 (advance_to_223 hs)).2 x hb hc).margin
  exact psi_margin_of_81 hc (middle_prefix.2 x hl hr)

/-- Dropping the nonnegative margin recovers the classical finite envelope. -/
theorem psiMargin.envelope {x : ℝ} (h : psiMargin x) : psiEnvelope x := by
  unfold psiMargin at h
  exact
    le_trans h (mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num only)) (Real.sqrt_nonneg x))

/-- The improved estimate implies the Lee–Nosal envelope on [101,1423). -/
theorem psi_envelope_low {x : ℝ} (hl : 101 ≤ x) (hr : x < 1423) : psiEnvelope x := by
  exact (psi_margin_low hl hr).envelope

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
