/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSeedPhase
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortFactors
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortFactors
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSeedPhase
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPhaseMove

/-! # Rounding the prime phase without storing center tables -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Round a signed decimal coordinate to the nearest binary coordinate
with ties toward positive infinity. -/
@[expose]
def shortBinary (a : ℤ) : ℤ :=
  (a * 2 ^ 48 + 5 * 10 ^ 20) / 10 ^ 21

/-- Compute the phase from a nonnegative angle index, retaining only
the binary output and requiring no per-center approximation table. -/
@[expose]
def shortCenter (x : ℕ) : ℤ × ℤ :=
  let p := quarterPhase x
  (shortBinary p.1, shortBinary p.2)

/-- The Euclidean remainder bounds the signed residual for either sign. -/
private theorem short_binary_close (a : ℤ) :
    Nat.ble (Int.natAbs (a * 2 ^ 48 - shortBinary a * 10 ^ 21)) (10 ^ 21) = true := by
  rw [Nat.ble_eq, ← Int.ofNat_le, Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat, abs_le]
  let y := a * 2 ^ 48 + 5 * 10 ^ 20
  have h : shortBinary a * 10 ^ 21 + y % 10 ^ 21 = a * 2 ^ 48 + 5 * 10 ^ 20 :=
    Int.ediv_mul_add_emod y _
  exact
    ⟨by linarith only [h, Int.emod_nonneg y (by decide : (10 : ℤ) ^ 21 ≠ 0)], by
      linarith only [h, Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 10 ^ 21)]⟩

/-- The computed center always passes the coordinate comparison. -/
theorem short_center_close (x : ℕ) : shortPhaseClose (quarterPhase x) (shortCenter x) = true := by
  exact Bool.and_eq_true_iff.mpr ⟨short_binary_close _, short_binary_close _⟩

/-- If the positive angle index is within one binary unit of the true
angle t, the exponential error from the argument alone costs one unit. -/
private theorem short_angle_error {t : ℝ} {x : ℕ} (ht : |t - (x : ℝ) / 10 ^ 24| ≤ 1 / 2 ^ 48) :
    ‖Complex.exp (↑(-t) * Complex.I) - Complex.exp (Complex.I * (↑(-(x : ℚ) / 10 ^ 24 : ℚ) : ℂ))‖ ≤
      1 / 2 ^ 48 := by
  rw [mul_comm Complex.I, ← Complex.ofReal_ratCast, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast,
    Rat.cast_pow, Rat.cast_ofNat, neg_div]
  refine (phase_character_le _ _).trans ?_
  rw [neg_sub_neg, abs_sub_comm]
  exact ht

/-- A rounded amplitude with the endpoint rotation and a rounded product
turn the computed center into a seed for the multiplicative recurrence. -/
theorem short_center_seed {x : ℕ} (hx : (x : ℝ) / 10 ^ 24 ≤ 60000) {t : ℝ}
    (ht : |t - (x : ℝ) / 10 ^ 24| ≤ 1 / 2 ^ 48) {b r w : ℂ} (hb : ‖b‖ ≤ 1)
    (hr : ‖r - b‖ ≤ 1 / 2 ^ 48) (hw : ‖w - shortDecode (shortCenter x) * r‖ ≤ 1 / 2 ^ 48) :
    ‖w - Complex.exp (↑(-t) * Complex.I) * b‖ ≤ 8 / 2 ^ 48 := by
  exact
    short_phase_seed hx (short_center_close x) (Complex.norm_exp_ofReal_mul_I _).le hb
      (short_angle_error ht) hr hw

/-- Separate the center phase from the amplitude and the small endpoint
offset. The latter is shared by all centers with the same offset. -/
private theorem short_split {n : ℕ} (hn : 0 < n) (t δ : ℝ) :
    (n : ℂ) ^ (-(↑(1 / 2 : ℝ) + ↑(t + δ) * Complex.I)) =
      Complex.exp (↑(-(t * Real.log n)) * Complex.I) *
        (n : ℂ) ^ (-(↑(1 / 2 : ℝ) + ↑δ * Complex.I)) := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'), ← Complex.ofReal_log hp.le, ←
    Complex.exp_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_add]
  congr 1
  ring

/-- The integer center calculation gives the eight-unit power estimate
required for each seed in the factorization check. -/
theorem short_seed_power {n : ℕ} (hn : 0 < n) {t δ : ℝ} {x : ℕ} (hx : (x : ℝ) / 10 ^ 24 ≤ 60000)
    (ht : |t * Real.log n - (x : ℝ) / 10 ^ 24| ≤ 1 / 2 ^ 48) {r w : ℂ}
    (hr : ‖r - (n : ℂ) ^ (-(↑(1 / 2 : ℝ) + ↑δ * Complex.I))‖ ≤ 1 / 2 ^ 48)
    (hw : ‖w - shortDecode (shortCenter x) * r‖ ≤ 1 / 2 ^ 48) :
    ‖w - (n : ℂ) ^ (-(↑(1 / 2 : ℝ) + ↑(t + δ) * Complex.I))‖ ≤ 8 / 2 ^ 48 := by
  rw [short_split hn]
  refine short_center_seed hx ht (short_norm_le ?_ hn) hr hw
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, add_zero]

/-- A base is certified by the one-time amplitude table, a rounded
logarithmic argument and a single rounded multiplication. -/
def ShortSeed (t δ : ℝ) (n : ℕ) (w : ℂ) : Prop :=
  ∃ (x : ℕ) (r : ℂ),
    (x : ℝ) / 10 ^ 24 ≤ 60000 ∧
      |t * Real.log n - (x : ℝ) / 10 ^ 24| ≤ 1 / 2 ^ 48 ∧
      ‖r - (n : ℂ) ^ (-(↑(1 / 2 : ℝ) + ↑δ * Complex.I))‖ ≤ 1 / 2 ^ 48 ∧
      ‖w - shortDecode (shortCenter x) * r‖ ≤ 1 / 2 ^ 48

/-- Exact initialization at one, seed checks and local rounded products
supply the factor hypothesis in the endpoint trace. -/
theorem short_seed_factors {t δ : ℝ} {N : ℕ} {v : ℕ → ℂ} (h₁ : v 1 = 1)
    (h :
      ∀ n,
        2 ≤ n →
          n ≤ N →
          ShortSeed t δ n (v n) ∨
            ∃ p m : ℕ,
              2 ≤ p ∧ 0 < m ∧ n = p * m ∧ ShortSeed t δ p (v p) ∧ ‖v n - v p * v m‖ ≤ 1 / 2 ^ 48) :
    ShortFactors (↑(1 / 2 : ℝ) + ↑(t + δ) * Complex.I) N v := by
  intro n hn hu
  rcases Nat.eq_or_lt_of_le (show 1 ≤ n from hn) with he | hl
  · subst n
    left
    rw [h₁, Nat.cast_one, Complex.one_cpow, sub_self, norm_zero]
    norm_num only
  rcases h n hl hu with ⟨x, r, hx, ht, hr, hw⟩ | ⟨p, m, hp, hm, he, hs, hw⟩
  · exact Or.inl (short_seed_power hn hx ht hr hw)
  obtain ⟨x, r, hx, ht, hr, he'⟩ := hs
  exact
    Or.inr
      ⟨p, m, hp, hm, he, short_seed_power (lt_of_lt_of_le (by decide : 0 < 2) hp) hx ht hr he', hw⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
