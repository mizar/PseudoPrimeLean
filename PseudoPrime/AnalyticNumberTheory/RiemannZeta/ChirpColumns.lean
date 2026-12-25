/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpMultiply
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpInteger

/-! # Computing all Taylor layers from a single rounded amplitude -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Compute the j-th Taylor coefficient of a single column by repeated
multiplication by its rounded residual and division by the new degree. -/
def chirpCoeff (p r : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => p
  | j + 1 => chirpMulDiv (chirpCoeff p r j) r (j + 1)

/-- Moving to the next degree divides the complex residual by j+1.
The exact initial amplitude is already multiplied by the input chirp. -/
private theorem term_succ (w z u : ℂ) (j : ℕ) :
    w * (z ^ (j + 1) / ((j + 1).factorial : ℂ)) * u =
      w * (z ^ j / (j.factorial : ℂ)) * u * (z / (↑(j + 1 : ℕ) : ℂ)) := by
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Dividing a complex quantity by a positive natural does not increase
its norm. This applies to the residual and to its approximation error. -/
private theorem norm_div_succ (z : ℂ) (j : ℕ) : ‖z / (↑(j + 1 : ℕ) : ℂ)‖ ≤ ‖z‖ := by
  rw [norm_div, Complex.norm_natCast]
  refine div_le_self (norm_nonneg _) ?_
  exact_mod_cast Nat.succ_pos j

/-- The computed Taylor layers satisfy the hypotheses of the fixed-point
walk bound with amplitude sixteen and multiplier norm at most two. -/
theorem chirp_coeff_walk {w z : ℂ} {r : ℤ × ℤ} (p : ℤ × ℤ) (k : Fin 4096) (hw : ‖w‖ ≤ 8)
    (hz : ‖z‖ ≤ 1.571) (hr : ‖chirpDecode r - z‖ ≤ 1 / 2 ^ 80) (n : ℕ) :
    ChirpWalk (fun j ↦ chirpDecode (chirpCoeff p r j))
      (fun j ↦ w * (z ^ j / (j.factorial : ℂ)) * meshChirp k.val) n 16 2 := by
  constructor
  · intro j _
    rw [norm_mul, norm_meshChirp, mul_one, norm_mul]
    exact
      (mul_le_mul hw (residual_norm z hz j) (norm_nonneg _) (by norm_num only)).trans
        (by norm_num only)
  · intro j _
    refine
      ⟨chirpDecode r / (↑(j + 1 : ℕ) : ℂ), z / (↑(j + 1 : ℕ) : ℂ),
        (norm_div_succ z j).trans (by linarith only [hz]), ?_, term_succ w z _ j, ?_⟩
    · rw [← sub_div]
      exact (norm_div_succ _ j).trans hr
    · rw [chirpCoeff]
      exact chirp_mul_div_error _ _ (Nat.succ_pos j)

/-- At any degree through ten, a chirped starting value accurate to
4651 units suffices to meet the per-column allowance of five million units. -/
theorem chirp_coeff_error {w z : ℂ} {p r : ℤ × ℤ} {k : Fin 4096} (hw : ‖w‖ ≤ 8) (hz : ‖z‖ ≤ 1.571)
    (hp : ‖chirpDecode p - w * meshChirp k.val‖ ≤ 4651 / 2 ^ 80)
    (hr : ‖chirpDecode r - z‖ ≤ 1 / 2 ^ 80) {j : ℕ} (hj : j < 11) :
    ‖chirpDecode (chirpCoeff p r j) - w * (z ^ j / (j.factorial : ℂ)) * meshChirp k.val‖ ≤
      5000000 / 2 ^ 80 := by
  refine chirp_taylor_error (Nat.le_of_lt_succ hj) (chirp_coeff_walk p k hw hz hr j) ?_
  simpa only [chirpCoeff, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] using hp

/-- Integer data for one column at a fixed block. The start already
includes the quadratic chirp factor. The residual is stored in units
of 2^(-80), and the frequency determines its destination bin. -/
structure ChirpColumn where
  /-- Nearest transform frequency in the range from 0 to 4095. -/
  freq : Fin 4096
  /-- Real and imaginary parts of the pre-rotated starting amplitude. -/
  start : ℤ × ℤ
  /-- Signed imaginary part of the residual exponent. -/
  delta : ℤ

/-- Integer coefficient pair for degree j, using a purely imaginary
residual. Both components are grouped only after the rounded update. -/
def ChirpColumn.coeff (p : ChirpColumn) (j : ℕ) : ℤ × ℤ :=
  chirpCoeff p.start (0, p.delta) j

/-- Frequency sum of one component, selected by the projection s.
This is the mathematical specification of the input packing pass. -/
def chirpChannel {m : ℕ} (p : Fin m → ChirpColumn) (s : ℤ × ℤ → ℤ) (j : ℕ) : Fin 4096 → ℤ :=
  chirpIntBins (fun i ↦ (p i).freq) (fun i ↦ s ((p i).coeff j))

/-- The two common kernel words and all eleven pairs of coefficient words
are completely specified by the per-column data and the inverse chirp. -/
def chirpFromColumns {m : ℕ} (p : Fin m → ChirpColumn) (c d : Fin 4096 → ℤ) : ChirpSource :=
  chirpSource (chirpChannel p Prod.fst) (chirpChannel p Prod.snd) c d

/-- The analytic input obligations reduce to the starting amplitudes,
residuals and one common inverse chirp. All eleven Taylor layer bounds
and all digit capacities are derived from these data. -/
theorem chirp_inputs_of_starts {m : ℕ} (p : Fin m → ChirpColumn) {w z : Fin m → ℂ}
    {c d : Fin 4096 → ℤ} (hm : m ≤ 5500) (hw : ∑ i, ‖w i‖ ≤ 7.428) (hz : ∀ i, ‖z i‖ ≤ 1.571)
    (ht : ∀ i, ‖chirpValue (c i) (d i) - (meshChirp i.val)⁻¹‖ ≤ 1 / 2 ^ 80)
    (hp : ∀ i, ‖chirpDecode (p i).start - w i * meshChirp (p i).freq.val‖ ≤ 4651 / 2 ^ 80)
    (hr : ∀ i, ‖chirpDecode (0, (p i).delta) - z i‖ ≤ 1 / 2 ^ 80) :
    ChirpInputs (fun i ↦ (p i).freq) w z (chirpChannel p Prod.fst) (chirpChannel p Prod.snd) c
      d := by
  unfold chirpChannel
  refine chirp_inputs_of_columns hm hw hz ht ?_
  intro j hj i
  have hi := (Finset.single_le_sum (fun l _ ↦ norm_nonneg (w l)) (Finset.mem_univ i)).trans hw
  exact chirp_coeff_error (by linarith only [hi] : ‖w i‖ ≤ 8) (hz i) (hp i) (hr i) hj

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
