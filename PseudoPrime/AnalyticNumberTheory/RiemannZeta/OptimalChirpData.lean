/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpFields
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortPhase
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPhaseBlock
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPhaseBlock

/-! # Rational tests of the starting columns for the five transform bands -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Multiply a rational pair by twice the reciprocal of the critical-line
denominator at ordinate r. The result includes the conjugate-pair factor. -/
def startingPair (r : ℚ) (z : ℚ × ℚ) : ℚ × ℚ :=
  (2 * ((z.1 / 2 + z.2 * r) / (1 / 4 + r ^ 2)), 2 * ((z.2 / 2 - z.1 * r) / (1 / 4 + r ^ 2)))

/-- Rational angle for the first midpoint with the quadratic chirp
already included. Its only approximation is the replacement of pi. -/
def startingAngle (r a h : ℚ) (f : Fin 4096) : ℚ :=
  r * (a + 2048 * h) + chirpPi * ((f.val : ℚ) ^ 2 / 4096)

/-- The initial midpoint check compares the proposed integer pair
to the rounded exponential divided by the critical-line denominator. -/
def startingCheck (r a h : ℚ) (p : ChirpColumn) : Bool :=
  let v := startingAngle r a h p.freq
  shortCheck v && binaryClose p.start (startingPair r (shortExp (phaseIndexShort v)))

/-- All rational tests for one column, including the fixed residual
size, its accuracy, the initial amplitude and the repeated rotation. -/
def seedColumnCheck (r a h : ℚ) (p : ChirpColumn) (q : ℤ × ℤ) : Bool :=
  decide (10000 * |p.delta| ≤ 15708 * 2 ^ 80) &&
    binaryClose (0, p.delta) (0, 2048 * r * h - chirpPi * p.freq.val) &&
    startingCheck r a h p &&
    shortRotation q (r * (4096 * h))

/-- Check one record against the actual center at its index. Reject out-of-range indices. -/
def startTest {m : ℕ} (r : Fin m → ℚ) (a h : ℚ) (data : Fin m → ℕ) (j : ℕ) : Bool :=
  if hj : j < m then
    let i : Fin m := ⟨j, hj⟩
    seedColumnCheck (r i) a h (startColumn (data i)) (startStep (data i))
  else false

/-- A complete prefix supplies the initial hypothesis of the transform band theorem.
Use the index bound to remove the range check without expanding the table. -/
theorem start_checks_of_prefix {m : ℕ} {r : Fin m → ℚ} {a h : ℚ} {data : Fin m → ℕ}
    (hs : PhasePrefix (startTest r a h data) m) :
    ∀ i, seedColumnCheck (r i) a h (startColumn (data i)) (startStep (data i)) = true := by
  intro i
  simpa only [startTest, dite_eq_left i.isLt] using hs i.val i.isLt

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
