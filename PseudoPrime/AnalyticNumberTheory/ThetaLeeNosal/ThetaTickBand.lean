/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.EnvelopeTransfer
import Mathlib.Tactic.Linarith

/-! # Composition of lower theta bounds using integer logarithm ticks -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- A lower tick e at a supplies tick f at b and bounds x minus theta by
c times the square root on [a,b]. All ticks share the joint Chebyshev scale.
Adjacent tiles can be composed without repeating a logarithmic comparison. -/
def ThetaTickBand (c a b e f : ℕ) : Prop :=
  (e : ℝ) ≤ JointChebyshev.scale * Chebyshev.theta a →
    (f : ℝ) ≤ JointChebyshev.scale * Chebyshev.theta b ∧
      ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ b → x - Chebyshev.theta x ≤ c * Real.sqrt x

/-- Compose closed bands at a common tick. At the shared endpoint either
interval proves the same inequality. -/
theorem tick_join {c a b d e f g : ℕ} (h : ThetaTickBand c a b e f) (k : ThetaTickBand c b d f g) :
    ThetaTickBand c a d e g := by
  intro he
  obtain ⟨hf, hl⟩ := h he
  obtain ⟨hg, hr⟩ := k hf
  refine ⟨hg, fun x ha hd ↦ ?_⟩
  rcases le_total x (b : ℝ) with hb | hb
  · exact hl x ha hb
  · exact hr x hb hd

/-- Multiply the certified logarithm at the entrance by the prime count k.
The resulting increment transports the scaled lower bound to the next tile. -/
private theorem tick_gain {a b k e f : ℕ} (ha : 0 < a)
    (hg : (k : ℝ) * Real.log a ≤ Chebyshev.theta b - Chebyshev.theta a)
    (hf :
      f ≤
        e +
          k *
            (JointChebyshev.primeTicks JointChebyshev.gridTicks (JointChebyshev.gridTicks 32) a).1)
    (he : (e : ℝ) ≤ JointChebyshev.scale * Chebyshev.theta a) :
    (f : ℝ) ≤ JointChebyshev.scale * Chebyshev.theta b := by
  have hl := (JointChebyshev.primeTicks_sound ha.ne').1
  have h₁ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)
  have h₂ := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) JointChebyshev.scale)
  have h₃ := Nat.cast_le (α := ℝ) |>.mpr hf
  rw [Nat.cast_add, Nat.cast_mul] at h₃
  linarith only [h₁, h₂, h₃, he]

/-- A certified theta increment and the two integer coverage tests produce a
band. The lower bound for theta is monotone and r is at most the square root
of every real input in the closed tile. -/
theorem tick_tile {c a b e f : ℕ} (k r : ℕ) (ha : 0 < a)
    (hg : (k : ℝ) * Real.log a ≤ Chebyshev.theta b - Chebyshev.theta a) (hs : r ^ 2 ≤ a)
    (hf :
      f ≤
        e +
          k *
            (JointChebyshev.primeTicks JointChebyshev.gridTicks (JointChebyshev.gridTicks 32) a).1)
    (hw : JointChebyshev.scale * b ≤ e + JointChebyshev.scale * (c * r)) :
    ThetaTickBand c a b e f := by
  intro he
  refine ⟨tick_gain ha hg hf he, fun x hl hr ↦ ?_⟩
  have hroot := Real.le_sqrt_of_sq_le ((show (r : ℝ) ^ 2 ≤ a by exact_mod_cast hs).trans hl)
  have h₁ := mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg (α := ℝ) c)
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr hw
  simp only [Nat.cast_mul, Nat.cast_add] at h₂
  have h₃ : (b : ℝ) ≤ Chebyshev.theta a + c * (r : ℝ) := by
    apply
      le_of_mul_le_mul_left _
        (show (0 : ℝ) < JointChebyshev.scale by
          norm_num only [JointChebyshev.scale, Nat.cast_pow, Nat.cast_ofNat])
    linarith only [he, h₂]
  linarith only [h₁, h₃, hr, Chebyshev.theta_mono hl]

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
