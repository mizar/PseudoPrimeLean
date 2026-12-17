/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandMajorant
public import PseudoPrime.Analysis.IntegerIntervalComputed

/-! # Simultaneous enclosure of the first three divided differences -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The common integer scale for the three divided differences.
Two hundred ticks bound the remaining series after 36 terms. -/
def bandScale : ℤ :=
  10 ^ 40

/-- The value, first and second divided differences at the root, and
the third divided difference on the whole unit interval. Each field
encloses the corresponding tail at the same index and scale. -/
structure BandJet where
  value : Analysis.IntegerInterval
  first : Analysis.IntegerInterval
  second : Analysis.IntegerInterval
  third : Analysis.IntegerInterval

/-- Round a rational to an outward interval at the common scale. -/
def bandRound (x : ℚ) : Analysis.IntegerInterval :=
  Analysis.roundedConstant bandScale x.num x.den

/-- The rounded interval contains the rational as a real number. -/
theorem band_round (x : ℚ) : (bandRound x).Contains bandScale (x : ℝ) := by
  have h :=
    Analysis.roundedConstant_contains (p := x.num) (G := bandScale) (by decide) (d := x.den)
      (by exact_mod_cast x.den_pos)
  rw [Int.cast_natCast, ← Rat.cast_def] at h
  exact h

/-- Each Horner step advances all four tails by one coefficient.
The first three products use the squared root interval R. Only the
last product needs the full interval of squared frequencies. -/
def BandJet.step (b : BandJet) (R : Analysis.IntegerInterval) (x : ℚ) : BandJet :=
  ⟨(bandRound x).add (Analysis.roundedProduct bandScale R b.value),
    b.value.add (Analysis.roundedProduct bandScale R b.first),
    b.first.add (Analysis.roundedProduct bandScale R b.second),
    b.second.add (Analysis.roundedProduct bandScale ⟨0, bandScale⟩ b.third)⟩

/-- A jet encloses three series at ρ and the last series at every
y in the unit interval. Shifting the sequence resets its index. -/
def BandJet.Covers (b : BandJet) (f : ℕ → ℝ) (ρ : ℝ) (n : ℕ) : Prop :=
  let g := bandShift f ρ
  let e := bandShift g ρ
  b.value.Contains bandScale (bandSeries f n ρ) ∧
    b.first.Contains bandScale (bandSeries g n ρ) ∧
    b.second.Contains bandScale (bandSeries e n ρ) ∧
    ∀ y ∈ Set.Icc (0 : ℝ) 1, b.third.Contains bandScale (bandSeries (bandShift e ρ) n y)

private theorem unit_contains {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Analysis.IntegerInterval.Contains ⟨0, bandScale⟩ bandScale y := by
  unfold Analysis.IntegerInterval.Contains
  rw [Int.cast_zero, zero_div, div_self (by norm_num only [bandScale] : (bandScale : ℝ) ≠ 0)]
  exact hy

/-- The four Horner recurrences maintain the enclosure even when
y coincides with the root. -/
theorem BandJet.Covers.step {b : BandJet} {z : ℕ → ℤ} {ρ : ℝ} {n : ℕ} {R : Analysis.IntegerInterval}
    (h : b.Covers (bandCoeffs z) ρ (n + 1)) (ht : BandTail (bandCoeffs z) 36 (1 / 10 ^ 38))
    (hr : |ρ| ≤ 1) (hR : R.Contains bandScale ρ) :
    (b.step R (bandCoefficient z n)).Covers (bandCoeffs z) ρ n := by
  obtain ⟨ha, hb, hc, hd⟩ := h
  have hg : 0 < bandScale := by decide
  have h1 := ht.shift hr
  have h2 := h1.shift hr
  refine ⟨?_, ?_, ?_, fun y hy ↦ ?_⟩
  · rw [ht.step hr]
    exact
      Analysis.IntegerInterval.add_contains (band_round _)
        (Analysis.roundedProduct_contains hg hR ha)
  · rw [h1.step hr]
    exact Analysis.IntegerInterval.add_contains ha (Analysis.roundedProduct_contains hg hR hb)
  · rw [h2.step hr]
    exact Analysis.IntegerInterval.add_contains hb (Analysis.roundedProduct_contains hg hR hc)
  have hy' : |y| ≤ 1 := (abs_of_nonneg hy.1).le.trans hy.2
  rw [(h2.shift hr).step hy']
  exact
    Analysis.IntegerInterval.add_contains hc
      (Analysis.roundedProduct_contains hg (unit_contains hy) (hd y hy))

end PseudoPrime.PrimeTestBounds.MillerRabin
