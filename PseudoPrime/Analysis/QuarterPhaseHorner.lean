/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.QuarterPhaseIntervals
public import PseudoPrime.Analysis.IntegerIntervalHorner
public import PseudoPrime.Analysis.ComputedPhaseRotation

/-! # Quarter-turn phase certificates from computed Horner intervals -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Compute a quarter-turn phase rectangle using a Taylor enclosure and two outward-rounded
complex squares. The two errors `e` and `d` widen the Taylor result and reduced-phase result,
respectively. The final rotation is selected by the supplied residue modulo four. -/
def quarterComputedResult (X : IntegerInterval) (G e d : ℤ) (j : Fin 4) :
    IntegerInterval × IntegerInterval :=
  let H := intervalPhaseHorner G X 24 0
  let A := roundedPhaseDouble G (H.1.widen e) (H.2.widen e)
  let B := roundedPhaseDouble G A.1 A.2
  quarterRotate (B.1.widen d) (B.2.widen d) j

/-- A computed Horner interval and two computed complex squares enclose a rational small-angle
center. A certified distance from the true reduced phase and the checked quarter-turn residue
then give containment for the original phase. Both squaring steps use outward rounding and need
no intermediate product witnesses. -/
theorem quarter_computed_contains (X : IntegerInterval) (G e d : ℤ) (q : ℚ) (x : ℝ) (k : ℤ)
    (j : Fin 4) (hG : 0 < G) (hq : X.Contains G (q : ℝ)) (hd : |(q : ℝ)| ≤ 1 / 4)
    (he : (1 / 2 ^ 120 : ℝ) ≤ (e : ℝ) / G) (hj : k % 4 = j.val)
    (hdelta : |x - k * (Real.pi / 2) - 4 * (q : ℝ)| ≤ (d : ℝ) / G) :
    complexIntervalContains (quarterComputedResult X G e d j).1 (quarterComputedResult X G e d j).2
      G (Complex.exp ((x : ℂ) * Complex.I)) := by
  have ht := intervalHorner25_phase q hG hq hd he
  have h1 := rounded_phase_double_contains hG ht
  have h2 := rounded_phase_double_contains hG h1
  have hc : (q : ℝ) + q + (q + q) = 4 * q := by ring
  rw [hc] at h2
  have hr := phase_perturb_contains h2 hdelta
  have hz := quarterRotate_contains _ _ G _ k j hj hr
  have hx : x = (x - k * (Real.pi / 2)) + k * (Real.pi / 2) := by rw [sub_add_cancel]
  rw [hx, exp_quarter_turn]
  exact hz

/-- Certified intervals for the phase and π, integer bounds on their computed remainder, and a
small rational center certify the fully computed quarter-turn phase rectangle. The endpoint
comparisons establish the perturbation bound; no intermediate squaring witnesses or external
phase table are needed. This is the soundness interface for compact endpoint certificates. -/
theorem quarter_computed_checked (X A P : IntegerInterval) (G e d c : ℤ) (q : ℚ) (x : ℝ) (k : ℤ)
    (j : Fin 4) (hG : 0 < G) (hq : X.Contains G (q : ℝ)) (hd : |(q : ℝ)| ≤ 1 / 4)
    (he : (1 / 2 ^ 120 : ℝ) ≤ (e : ℝ) / G) (hj : k % 4 = j.val) (hx : A.Contains G x)
    (hpi : P.Contains G Real.pi) (hcenter : 4 * (q : ℝ) = (c : ℝ) / G)
    (hl : c - d ≤ (quarterRemainder G k A P).lower)
    (hu : (quarterRemainder G k A P).upper ≤ c + d) :
    complexIntervalContains (quarterComputedResult X G e d j).1 (quarterComputedResult X G e d j).2
      G (Complex.exp ((x : ℂ) * Complex.I)) := by
  have hr := quarterRemainder_contains (k := k) hG hx hpi
  have hdist := interval_center_distance hG hr hl hu
  rw [← hcenter] at hdist
  exact quarter_computed_contains X G e d q x k j hG hq hd he hj hdist

end PseudoPrime.Analysis
