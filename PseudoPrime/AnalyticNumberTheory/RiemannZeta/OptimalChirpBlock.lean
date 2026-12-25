/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpRows
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPackedBand

/-! # Centered transform blocks for the zero-head phase -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A sample in the block has signed offset j - 2048.
Its absolute value never exceeds half the transform length. -/
private theorem offset_bound (j : Fin 4096) : |(j.val : ℤ) - 2048| ≤ 2048 := by
  have ht : (j.val : ℤ) < 4096 := by exact_mod_cast j.isLt
  exact abs_le.mpr ⟨by linarith only [Int.natCast_nonneg j.val], by linarith only [ht]⟩

/-- Wrapping a negative offset adds one full period to every integer
frequency. Thus the centered and cyclic characters agree exactly. -/
private theorem offset_character (j f : Fin 4096) :
    Complex.exp (2 * Real.pi * ((j - 2048).val : ℂ) * f.val / 4096 * Complex.I) =
      Complex.exp (2 * Real.pi * ((j.val : ℂ) - 2048) * f.val / 4096 * Complex.I) := by
  have h := Fin.intCast_val_sub_eq_sub_add_ite j 2048
  rw [show (2048 : Fin 4096).val = 2048 by decide] at h
  have he := congrArg (fun z : ℤ ↦ (z : ℂ)) h
  split at he
  · simp only [Int.cast_natCast, Nat.cast_ofNat, Nat.cast_zero, add_zero, Int.cast_sub,
      Int.cast_ofNat] at he
    rw [he]
  · simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Nat.cast_ofNat, Int.cast_ofNat] at he
    rw [he,
      show
        2 * Real.pi * ((j.val : ℂ) - 2048 + 4096) * f.val / 4096 * Complex.I =
          2 * Real.pi * ((j.val : ℂ) - 2048) * f.val / 4096 * Complex.I +
            f.val * (2 * Real.pi * Complex.I)
        by ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Residual exponent at half a block after removing the nearest integer
frequency. At sample j this is multiplied by (j - 2048) / 2048. -/
@[expose]
noncomputable def chirpResidual (r h : ℝ) (f : Fin 4096) : ℂ :=
  (2048 * (r : ℂ) * h - Real.pi * f.val) * Complex.I

/-- Recombine the center value, Fourier character, and residual exponential
into the exact paired contribution at the sample. -/
private theorem chirp_wave (r u h : ℝ) (j f : Fin 4096) :
    2 * phaseWave r (u + 2048 * h) *
        Complex.exp (2 * Real.pi * ((j - 2048).val : ℂ) * f.val / 4096 * Complex.I) *
        Complex.exp (chirpResidual r h f * (↑((↑((j.val : ℤ) - 2048) : ℝ) / 2048) : ℂ)) =
      2 * phaseWave r (u + j.val * h) := by
  rw [offset_character, phaseWave, phaseWave, chirpResidual, ← mul_div_assoc, div_mul_eq_mul_div,
    div_mul_eq_mul_div, mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sub, Int.cast_sub,
    Int.cast_natCast, Int.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_natCast]
  ring_nf

/-- A complete transform block at origin u with spacing h and sample ceiling
t in thousandths. Each group uses scale G, shared rotations and eleven layers.
No numerical table appears in the public result for the block. -/
@[expose]
def ChirpBlock {m : ℕ} (g : Fin m → ℝ) (u h : ℝ) (G t : ℕ) : Prop :=
  ∃ (f : Fin m → Fin 4096) (a b : ℕ → Fin 4096 → ℤ) (c d : Fin 4096 → ℤ) (p q : ChirpWord),
    ChirpInputs f (fun i ↦ 2 * phaseWave (g i) (u + 2048 * h)) (fun i ↦ chirpResidual (g i) h (f i))
        a b c d ∧
      (∀ i : Fin 4096, p.read i.val = c i) ∧
      (∀ i : Fin 4096, q.read i.val = d i) ∧
      ∀ r < 128, chirpGroup (chirpLayers a b c d 11) p q G t r = true

/-- Every integer test in a certified block bounds the exact phase at the
corresponding grid point, including both sides of the centered wrap. -/
theorem phase_of_chirp_block {m : ℕ} {g : Fin m → ℝ} {u h : ℝ} {G t : ℕ} (hb : ChirpBlock g u h G t)
    (hG : 18000 ≤ G) (hU : G ≤ 21000) (ht : 16384 / (G : ℝ) + 0.100 ≤ t / 1000) (j : Fin 4096) :
    |zeroHeadPhase g (u + j.val * h)| ≤ t / 1000 := by
  obtain ⟨f, a, b, c, d, p, q, he, hp, hq, hc⟩ := hb
  have hz (i : Fin m) : (chirpResidual (g i) h (f i)).re = 0 := by
    simp only [chirpResidual, Complex.mul_I_re, Complex.sub_im, Complex.mul_im, Complex.ofReal_im,
      Complex.im_ofNat, Complex.natCast_im, zero_mul, mul_zero, add_zero, sub_zero, neg_zero]
  have hm := phase_of_chirp_groups he hz hG hU ht p q hp hq hc j (offset_bound j)
  simp only [chirp_wave, ← Finset.mul_sum, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero] at hm
  exact hm

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
