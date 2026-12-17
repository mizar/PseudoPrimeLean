/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandJet

/-! # Full evaluation of the bounded series tails -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The common starting enclosure for the 36th tails, at scale 10^40. -/
def bandJetStart : BandJet :=
  let b : Analysis.IntegerInterval := ⟨-200, 200⟩
  ⟨b, b, b, b⟩

private theorem tail_start {f : ℕ → ℝ} {y : ℝ} (h : BandTail f 36 (1 / 10 ^ 38)) (hy : |y| ≤ 1) :
    Analysis.IntegerInterval.Contains ⟨-200, 200⟩ bandScale (bandSeries f 36 y) := by
  have ht := h.bound hy 0
  rw [zero_add, pow_zero, mul_one] at ht
  have hb := abs_le.mp ht
  unfold Analysis.IntegerInterval.Contains
  norm_num only [bandScale] at hb ⊢
  exact hb

/-- Compute m Horner steps, from index n + m down to index n.
Only the final four scalar intervals escape the computation. -/
def bandSweep (z : ℕ → ℤ) (R : Analysis.IntegerInterval) (n : ℕ) : ℕ → BandJet
  | 0 => bandJetStart
  | m + 1 => (bandSweep z R (n + 1) m).step R (bandCoefficient z n)

/-- Start with the uniform tail at 36 and propagate the four
enclosures backwards to any earlier index. -/
theorem band_sweep_covers {z : ℕ → ℤ} {ρ : ℝ} {R : Analysis.IntegerInterval}
    (ht : BandTail (bandCoeffs z) 36 (1 / 10 ^ 38)) (hr : |ρ| ≤ 1) (hR : R.Contains bandScale ρ)
    (n m : ℕ) (he : n + m = 36) : (bandSweep z R n m).Covers (bandCoeffs z) ρ n := by
  induction m generalizing n with
  | zero =>
    rw [Nat.add_zero] at he
    subst n
    have h1 := ht.shift hr
    have h2 := h1.shift hr
    exact
      ⟨tail_start ht hr, tail_start h1 hr, tail_start h2 hr, fun _ hy ↦
        tail_start (h2.shift hr) ((abs_of_nonneg hy.1).le.trans hy.2)⟩
  | succ m ih =>
    rw [bandSweep]
    exact
      (ih (n + 1)
            (by
              rw [Nat.add_right_comm, Nat.add_assoc]; exact he)).step
        ht hr hR

/-- For a paired low row the full sweep uses the same height
bound as the sine sign computation. -/
theorem ShortRow.Paired.sweep {w : ShortRow} (hp : w.Paired) {ρ : ℝ} {R : Analysis.IntegerInterval}
    (hr : |ρ| ≤ 1) (hR : R.Contains bandScale ρ) :
    (bandSweep w.height R 0 36).Covers (bandCoeffs w.height) ρ 0 := by
  exact band_sweep_covers (band_coeff_tail (fun i hi ↦ (hp.2 ⟨i, hi⟩).2)) hr hR _ _ rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
