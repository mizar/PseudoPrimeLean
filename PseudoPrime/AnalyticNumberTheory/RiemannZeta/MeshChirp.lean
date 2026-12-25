/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PseudoPrime.Analysis.SignedCycle

/-! # Transforming a 4096-point phase sum by a cyclic convolution -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At scale 2^80 the two offsets 17 and 2 cover a transform coefficient
and a unit rotation. Their 4096-point product fits the packed capacity
test even if all pairs of indices were charged to a single digit. -/
theorem chirp_cycle (x y : Fin 4096 → ℤ) (k : Fin 4096) (hx : ∀ i, |x i| ≤ 17 * 2 ^ 80)
    (hy : ∀ i, |y i| ≤ 2 * 2 ^ 80) :
    (Analysis.meshDigit
            (Analysis.meshCycle 4096 (Analysis.shiftPack (17 * 2 ^ 80) x)
              (Analysis.shiftPack (2 * 2 ^ 80) y))
            k.val :
          ℤ) -
        Analysis.cycleBias (17 * 2 ^ 80) (2 * 2 ^ 80) x y =
      ∑ i, x i * y (k - i) := by
  refine Analysis.signed_cycle _ _ _ _ _ (W := (34 * 2 ^ 80) * (4 * 2 ^ 80)) ?_ ?_ ?_ ?_
  · exact fun i ↦ neg_le_iff_add_nonneg.mp (abs_le.mp (hx i)).1
  · exact fun i ↦ neg_le_iff_add_nonneg.mp (abs_le.mp (hy i)).1
  · decide
  · intro i j
    refine Nat.mul_le_mul ?_ ?_
    · rw [Int.toNat_le]
      exact (add_le_add_left (abs_le.mp (hx i)).2 _).trans (by decide)
    · rw [Int.toNat_le]
      exact (add_le_add_left (abs_le.mp (hy j)).2 _).trans (by decide)

/-- The positive quadratic phase for the 4096-point transform.
An integer argument also allows negative differences before wrapping. -/
noncomputable def meshChirp (t : ℤ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * t ^ 2 / 4096 * Complex.I)

/-- The chirp has unit norm, so applying it to transform inputs and outputs
does not magnify their absolute errors. -/
theorem norm_meshChirp (t : ℤ) : ‖meshChirp t‖ = 1 := by
  have h := Complex.norm_exp_ofReal_mul_I (Real.pi * (t : ℝ) ^ 2 / 4096)
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_intCast,
    Complex.ofReal_ofNat] at h
  exact h

/-- A full turn of the even-length transform changes the exponent by
an integer multiple of 2πi. Thus one cyclic wrap preserves the chirp. -/
theorem meshChirp_period (t : ℤ) : meshChirp (t + 4096) = meshChirp t := by
  unfold meshChirp
  rw [show
      (Real.pi : ℂ) * ((↑(t + 4096 : ℤ) : ℂ) ^ 2) / 4096 * Complex.I =
        (Real.pi : ℂ) * t ^ 2 / 4096 * Complex.I + (↑(t + 2048 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
      by
      simp only [Int.cast_add, Int.cast_ofNat]
      ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Reducing an index difference modulo 4096 keeps the quadratic phase.
This identifies the cyclic kernel with the unrestricted difference kernel. -/
private theorem chirp_sub (k i : Fin 4096) :
    meshChirp (k - i).val = meshChirp ((k.val : ℤ) - i.val) := by
  rw [Fin.intCast_val_sub_eq_sub_add_ite]
  split
  · rw [Nat.cast_zero, add_zero]
  · exact meshChirp_period _

/-- Completing the square converts the positive Fourier character into
two chirps and the reciprocal chirp at the cyclic difference. -/
theorem chirp_character (k i : Fin 4096) :
    meshChirp k.val * (meshChirp i.val * (meshChirp (k - i).val)⁻¹) =
      Complex.exp (2 * Real.pi * (k.val : ℂ) * i.val / 4096 * Complex.I) := by
  rw [chirp_sub]
  unfold meshChirp
  rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [Int.cast_sub, Int.cast_natCast]
  ring

/-- For any complex inputs, one cyclic convolution with the inverse chirp
evaluates the unnormalised positive transform at every index. -/
theorem chirp_transform (v : Fin 4096 → ℂ) (k : Fin 4096) :
    meshChirp k.val * (∑ i, (v i * meshChirp i.val) * (meshChirp (k - i).val)⁻¹) =
      ∑ i, v i * Complex.exp (2 * Real.pi * (k.val : ℂ) * i.val / 4096 * Complex.I) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← chirp_character]
  ring

/-- Decode the signed product of two components with scale 2^80.
The value remains an integer in scale 2^160 until after the output rotation. -/
def chirpDigit (x y : Fin 4096 → ℤ) (k : Fin 4096) : ℤ :=
  (Analysis.meshDigit
        (Analysis.meshCycle 4096 (Analysis.shiftPack (17 * 2 ^ 80) x)
          (Analysis.shiftPack (2 * 2 ^ 80) y))
        k.val :
      ℤ) -
    Analysis.cycleBias (17 * 2 ^ 80) (2 * 2 ^ 80) x y

/-- Four real packed cyclic products implement the exact complex convolution
of integer inputs and rotations. No division or rounding occurs in this step. -/
theorem chirp_components (a b c d : Fin 4096 → ℤ) (k : Fin 4096) (ha : ∀ i, |a i| ≤ 17 * 2 ^ 80)
    (hb : ∀ i, |b i| ≤ 17 * 2 ^ 80) (hc : ∀ i, |c i| ≤ 2 * 2 ^ 80) (hd : ∀ i, |d i| ≤ 2 * 2 ^ 80) :
    (↑(chirpDigit a c k - chirpDigit b d k) : ℂ) +
        (↑(chirpDigit a d k + chirpDigit b c k) : ℂ) * Complex.I =
      ∑ i, ((a i : ℂ) + b i * Complex.I) * ((c (k - i) : ℂ) + d (k - i) * Complex.I) := by
  unfold chirpDigit
  rw [chirp_cycle a c k ha hc, chirp_cycle b d k hb hd, chirp_cycle a d k ha hd,
    chirp_cycle b c k hb hc, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Int.cast_sum,
    Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
