/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpProducts
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpInteger

/-! # Alternating real and imaginary residual powers -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Store the single active coordinate of the j-th power. The residual
is purely imaginary, so the unused coordinate vanishes after rounding. -/
def powerScalar (d : ℤ) (j : ℕ) : ℤ :=
  let t := chirpPower (0, d) j
  if j % 2 == 0 then t.1 else t.2

/-- Rounding zero at any positive divisor returns zero. -/
private theorem zero_round {b : ℤ} (hb : 0 < b) : Analysis.chirpRound 0 b = 0 := by
  rw [Analysis.chirpRound, zero_add]
  exact Int.ediv_eq_zero_of_lt hb.le (by linarith only [hb])

/-- Each multiplication by the imaginary residual moves the active
coordinate to the opposite axis. The zero input rounds to exactly zero. -/
private theorem power_inactive (d : ℤ) (j : ℕ) :
    (if j % 2 == 0 then (chirpPower (0, d) j).2 else (chirpPower (0, d) j).1) = 0 := by
  induction j with
  | zero => rfl
  | succ j
    ih =>
    have hb : 0 < (↑(j + 1 : ℕ) : ℤ) * 2 ^ 79 :=
      mul_pos (Int.natCast_pos.mpr (Nat.succ_pos j)) (by decide)
    have hs : chirpPower (0, d) (j + 1) = chirpMulDiv (chirpPower (0, d) j) (0, d) (j + 1) := by
      rw [chirpPower, chirpPower, chirpCoeff]
    have he : ((j + 1) % 2 == 0) = !(j % 2 == 0) := by
      rw [Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [h] <;> decide
    rw [hs, he]
    cases h : (j % 2 == 0) <;>
      simp only [h, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;>
      simp only [chirpMulDiv, ih, mul_zero, zero_mul, sub_zero, add_zero, zero_round hb]

/-- Reconstructing the axis from the parity and the active scalar gives
the exact rounded complex power for every degree. -/
theorem power_axis_eq (d : ℤ) (j : ℕ) : powerAxis j (powerScalar d j) = chirpPower (0, d) j := by
  have hi := power_inactive d j
  cases h : (j % 2 == 0) <;>
    simp only [powerAxis, powerScalar, h, Bool.false_eq_true, ↓reduceIte] at hi ⊢
  · exact Prod.ext hi.symm rfl
  · exact Prod.ext rfl hi.symm

/-- The active coordinate fits the three-unit bound for the field reader.
The exact normalized power has norm at most two, and the accumulated
rounding error is smaller than one. -/
theorem power_scalar_bound {z : ℂ} {d : ℤ} (hz : ‖z‖ ≤ 1.571)
    (hr : ‖chirpDecode (0, d) - z‖ ≤ 1 / 2 ^ 80) (j : ℕ) (hj : j < 11) :
    |powerScalar d j| ≤ 3 * 2 ^ 80 := by
  have he := chirp_power_error hz hr hj
  have hn := (norm_le_norm_sub_add _ _).trans (add_le_add he (residual_norm z hz j))
  have ht := chirp_digit_bounds (B := 3) (hn.trans (by norm_num only))
  unfold powerScalar
  dsimp only
  split
  · exact ht.1
  · exact ht.2

/-- The reusable scalar word for a pure imaginary residual. The entire
word is independent of the initial value and of the block number. -/
def powerWord (d : ℤ) : ℤ :=
  powerPack 11 (powerScalar d)

/-- Apply the shared word to the two signed amplitude components and
recover the packed degree pairs, with 100 bits per component. -/
def ChirpColumn.powerTerms (p : ChirpColumn) : ℕ :=
  powerProducts p.start.1 p.start.2 (powerWord p.delta)

/-- The starting error budget and the unit norm of the chirp give the
amplitude bound used in both products. -/
theorem power_start_bound (p : ChirpColumn) {w : ℂ} (hw : ‖w‖ ≤ 8)
    (hp : ‖chirpDecode p.start - w * meshChirp p.freq.val‖ ≤ 4651 / 2 ^ 80) :
    |p.start.1| ≤ 9 * 2 ^ 80 ∧ |p.start.2| ≤ 9 * 2 ^ 80 := by
  have hn := (norm_le_norm_sub_add _ _).trans (add_le_add hp (le_refl _))
  rw [norm_mul, norm_meshChirp, mul_one] at hn
  apply chirp_digit_bounds (B := 9)
  exact
    hn.trans
      (by
        rw [Int.cast_ofNat]; linarith only [hw])

/-- Under the existing block hypotheses the two-product word represents
exactly the eleven complex coefficients used by the analytic input bound. -/
theorem power_terms_eq (p : ChirpColumn) {w z : ℂ} (hw : ‖w‖ ≤ 8) (hz : ‖z‖ ≤ 1.571)
    (hp : ‖chirpDecode p.start - w * meshChirp p.freq.val‖ ≤ 4651 / 2 ^ 80)
    (hr : ‖chirpDecode (0, p.delta) - z‖ ≤ 1 / 2 ^ 80) :
    (p.powerTerms : ℤ) = powerPack 11 (fun j ↦ powerPair (p.powerCoeff j)) := by
  obtain ⟨hx, hy⟩ := power_start_bound p hw hp
  rw [ChirpColumn.powerTerms, powerWord, power_products_eq hx hy (power_scalar_bound hz hr)]
  simp only [power_axis_eq, ChirpColumn.powerCoeff]

/-- Each resulting component fits the bias used for summation. This
follows from the normalized power bound and the rounded product error. -/
theorem power_coeff_bounds (p : ChirpColumn) {w z : ℂ} (hw : ‖w‖ ≤ 8) (hz : ‖z‖ ≤ 1.571)
    (hp : ‖chirpDecode p.start - w * meshChirp p.freq.val‖ ≤ 4651 / 2 ^ 80)
    (hr : ‖chirpDecode (0, p.delta) - z‖ ≤ 1 / 2 ^ 80) (j : ℕ) (hj : j < 11) :
    |(p.powerCoeff j).1| ≤ 32 * 2 ^ 80 ∧ |(p.powerCoeff j).2| ≤ 32 * 2 ^ 80 := by
  have he := chirp_product_error hw hz hp hr hj
  have hn := (norm_le_norm_sub_add _ _).trans (add_le_add he (le_refl _))
  rw [norm_mul, norm_meshChirp, mul_one, norm_mul] at hn
  have hm := mul_le_mul hw (residual_norm z hz j) (norm_nonneg _) (by norm_num only)
  apply chirp_digit_bounds (B := 32)
  exact
    hn.trans
      (by
        rw [Int.cast_ofNat]; linarith only [hm])

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
