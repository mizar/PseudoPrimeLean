/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickTransfer
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles1000000
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.PsiSharpComparison

/-! # Early theta bounds from the first packed window -/

public section

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- Close the initial twelve tiles at 1049152 to recover the historical
intermediate tick. These are the same cells as in the first sieve window. -/
private theorem entry1049152 :
    ((1047925490588994811 : ℕ) : ℝ) ≤
      JointChebyshev.scale * Chebyshev.theta (1049152 : ℕ) := by
  have h₁ := tick_join (tick_join cell1000000 cell1004096) (tick_join cell1008192 cell1012288)
  have h₂ := tick_join (tick_join cell1016384 cell1020480) (tick_join cell1024576 cell1028672)
  have h₃ := tick_join (tick_join cell1032768 cell1036864) (tick_join cell1040960 cell1045056)
  exact (tick_join (tick_join h₁ h₂) h₃ million_tick_le).1

/-- The packed count on (1049152,1050176] supplies a lower bound at 1050624.
Only this partial tile is needed to retain the old intermediate endpoint. -/
theorem theta_entry_1050624 : ((5243944 / 5) : ℝ) ≤ Chebyshev.theta 1050624 := by
  have hg := packed_gain_4096 1049152 1050176 7 74 (by decide) (by decide) (by decide)
    (by decide +kernel)
  have hl := JointChebyshev.log_tick_four (n := 1049152) (m := 130000) (by decide)
    (by decide +kernel)
  have he := entry1049152
  norm_num only [JointChebyshev.scale, Nat.cast_pow, Nat.cast_ofNat] at hg hl he
  have hm := Chebyshev.theta_mono (show (1050176 : ℝ) ≤ 1050624 by norm_num only)
  linarith only [hg, hl, he, hm]

/-- Through the end of the first window the lower margin follows from the
joint bound up to one million and coefficient six thereafter. -/
private theorem first_margin {x : ℝ} (hx : 2657 ≤ x) (hy : x ≤ 1131072) :
    thetaLowerMargin x := by
  rcases le_total x 1000000 with h | h
  · exact lower_margin_million hx h
  exact margin_of_six h ((window1000000 million_tick_le).2 x h hy)

/-- Restrict the first sharp window to [1000000,1004800] and discard the margin. -/
theorem theta_lower_million_1004800 {x : ℝ} (hx : 1000000 ≤ x) (hy : x ≤ 1004800) :
    (x - Chebyshev.theta x) / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) := by
  exact (first_margin (by linarith only [hx]) (by linarith only [hy])).weaken

/-- Restrict the first sharp window to [2657,1004800] and discard the margin. -/
theorem theta_lower_2657_1004800 {x : ℝ} (hx : 2657 ≤ x) (hy : x ≤ 1004800) :
    (x - Chebyshev.theta x) / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) := by
  exact (first_margin hx (by linarith only [hy])).weaken

/-- Restrict the first sharp window to [2657,1050624] and discard the margin. -/
theorem theta_lower_2657_1050624 {x : ℝ} (hx : 2657 ≤ x) (hy : x ≤ 1050624) :
    (x - Chebyshev.theta x) / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) := by
  exact (first_margin hx (by linarith only [hy])).weaken

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
