/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincPhaseSum
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincPhaseInterpolation

/-! # Shared endpoint bounds for the middle theta phase -/

public section

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The signed linear cap for a phase argument v. Its slope is 13/100
and its value at 17.5 retains the 0.040 interpolation margin. -/
@[expose]
noncomputable def phaseCap (v : ℝ) : ℝ :=
  398 / 1000 + 13 / 100 * (v - 35 / 2)

/-- A closed rational interval on which all admissible ordinate tuples
satisfy the linear upper bound for the nonnegative part of the phase.
Only the two endpoints appear in the interface to adjacent intervals. -/
@[expose]
def phaseStrip (a b : ℚ) : Prop :=
  ∀ g : Fin 29 → ℝ,
    (∀ i, 0 ≤ g i) →
      RiemannZeta.LowZero100LowerBounds g →
      RiemannZeta.LowZero100UpperBounds g →
      ∀ v ∈ Set.Icc (a : ℝ) (b : ℝ), max 0 (RiemannZeta.zeroHeadPhase g v) ≤ phaseCap v

/-- Adjacent closed strips with a common endpoint give the same phase
bound on their union. Split the real argument at the shared endpoint. -/
theorem phaseStrip.join {a b c : ℚ} (h : phaseStrip a b) (k : phaseStrip b c) : phaseStrip a c := by
  intro g hp hl hu v hv
  rcases le_total v (b : ℝ) with ht | ht
  · exact h g hp hl hu v ⟨hv.1, ht⟩
  · exact k g hp hl hu v ⟨ht, hv.2⟩

/-- Endpoint bounds and the curvature correction imply the linear cap
on a whole strip. A shift of the nominal left endpoint cancels the shift
in the interpolation theorem. Include zero before applying the correction. -/
theorem phaseStrip.of_bounds {a b A B : ℚ} (ha : RiemannZeta.sincPhaseUpper a ≤ A)
    (hb : RiemannZeta.sincPhaseUpper b ≤ B)
    (h :
      0 ≤ a ∧
        a + 1 / 2800 ≤ b ∧
        b ≤ 27 ∧ max 0 (max A B) + 3611 * (b - a) ^ 2 / 8 ≤ 398 / 1000 + 13 / 100 * (a - 35 / 2)) :
    phaseStrip a b := by
  intro g hp hl hu v hv
  obtain ⟨ha₀, hab, hb₁, hq⟩ := h
  have ha' :=
    (RiemannZeta.sincPhaseUpper_sound a ha₀ (by linarith only [hab, hb₁]) g hl hu).trans
      (Rat.cast_le.mpr ha)
  have hb' :=
    (RiemannZeta.sincPhaseUpper_sound b (by linarith only [ha₀, hab]) hb₁ g hl hu).trans
      (Rat.cast_le.mpr hb)
  have hs := (Rat.cast_le (K := ℝ)).mpr hab
  have hc := (Rat.cast_le (K := ℝ)).mpr hq
  norm_num only [Rat.cast_add, Rat.cast_max, Rat.cast_pow, Rat.cast_zero, Rat.cast_sub,
    Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] at hs hc
  have he :=
    RiemannZeta.signed_phase_shifted_cell g hp hu hs
      (by
        rw [add_sub_cancel_right]; exact ha' :
        RiemannZeta.zeroHeadPhase g ((a : ℝ) + 1 / 2800 - 1 / 2800) ≤ (A : ℝ))
      hb'
      (show v ∈ Set.Icc ((a : ℝ) + 1 / 2800 - 1 / 2800) (b : ℝ) by
        rw [add_sub_cancel_right]; exact hv)
  rw [show (b : ℝ) - (a + 1 / 2800) + 1 / 2800 = b - a by ring] at he
  have hn : (0 : ℝ) ≤ max 0 (max (A : ℝ) (B : ℝ)) := le_max_left _ _
  unfold phaseCap
  exact
    max_le (by linarith only [hc, hn, sq_nonneg ((b : ℝ) - a), hv.1])
      (by linarith only [he, hc, hv.1])

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
