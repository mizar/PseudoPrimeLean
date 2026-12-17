/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTailBound
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00

/-! # Integrated bounds for low row one -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem low_one_tails :
    lowRow1.tailSum 1 389 = -1272241400717094600211160298641504399260 ∧
      lowRow1.tailSum 3 389 = -2303492888867425273806399270618690650004 := by
  constructor
  · decide +kernel
  · decide +kernel

private theorem second_data (r : ℕ) (hr : r = 1 ∨ r = 3) :
    lowRow1.tailNode r 1210 = -25704464668965600 ∧
      lowRow1.tailSlope r 1210 = 93540765552321000 ∧ lowRow1.tailSlope r 1599 = 96823041616900 := by
  rcases hr with h | h
  · subst r
    decide +kernel
  · subst r
    decide +kernel

/-- Charge the fixed tail and gamma terms once for multiplier 1.
Each cutoff then needs only its direct integer score. -/
theorem low_one_bound_1 (hrh : RiemannHypothesis) {m : ℕ} {D : ℝ}
    (h :
      D <
        ((directScore lowRow1 1 m : ℝ) + 400204434385363060401223322870443471859223680) /
          89964491235505066808768000000000000000000000) :
    lowRow1.LowBound 1 m D := by
  have hl : lowRow1.s * lowRow1.n = 1600 := by decide +kernel
  have hw : lowRow1.W = 28113903511095333377740 := by decide +kernel
  have hg : lowRow1.G = -125076631337494467191514 := by decide +kernel
  apply low_row_1_valid.of_tail_sum hl hrh (by decide)
  obtain ⟨x, p, q⟩ := second_data 1 (.inl rfl)
  dsimp only
  rw [x, p, q, hw, hg, low_one_tails.1]
  norm_num only [gammaScale]
  rw [min_eq_right (by norm_num only)]
  linarith only [h]

/-- Charge the fixed tail and gamma terms once for multiplier 3.
Each cutoff then needs only its direct integer score. -/
theorem low_one_bound_3 (hrh : RiemannHypothesis) {m : ℕ} {D : ℝ}
    (h :
      D <
        ((directScore lowRow1 3 m : ℝ) + 1200661874897706839845357875223340201899199872) /
          89964491235505066808768000000000000000000000) :
    lowRow1.LowBound 3 m D := by
  have hl : lowRow1.s * lowRow1.n = 1600 := by decide +kernel
  have hw : lowRow1.W = 28113903511095333377740 := by decide +kernel
  have hg : lowRow1.G = -125076631337494467191514 := by decide +kernel
  apply low_row_1_valid.of_tail_sum hl hrh (by decide)
  obtain ⟨x, p, q⟩ := second_data 3 (.inr rfl)
  dsimp only
  rw [x, p, q, hw, hg, low_one_tails.2]
  norm_num only [gammaScale]
  rw [min_eq_right (by norm_num only)]
  linarith only [h]

end PseudoPrime.PrimeTestBounds.MillerRabin
