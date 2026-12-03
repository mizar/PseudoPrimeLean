/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186Shifted
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186FiniteGap
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186FiniteGap
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186FiniteEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186ForwardAbel

/-! # Shifted K186 finite comparison -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At fixed cutoff height only the conductor term varies with the input logarithm. -/
theorem k186_envelope_translate (C L x ε : ℝ) :
    k186FiniteEnvelope C (L + ε) x - k186FiniteEnvelope C L x =
      2 * ε *
        (Real.exp (-(11 / 4 : ℝ) * (5 + x)) *
          HighGaussianKernel.k186.realProfile.eval (5 + x)) := by
  unfold k186FiniteEnvelope
  ring

/-- For every cutoff height at least thirty, shifts through 2.97 retain
the certified forward gap with an additional `1 / 1000`. -/
theorem k186_shifted_forward_gap (hRH : RiemannHypothesis) {x s : ℝ} (hx : 30 ≤ x)
    (hs : s ∈ Set.Icc 0 (297 / 100)) :
    let L := Real.exp (x / 2) / gaussianK186FarScale + s
    k186FiniteGap x + 1 / 1000 ≤ k186FiniteForward x - (3 / 8 * L + k186FiniteLoss L x) := by
  let L₀ := Real.exp (x / 2) / gaussianK186FarScale
  have ht := k186_envelope_translate 78548 L₀ x s
  have hm := k186_shift_margin (z := 5 + x) (by linarith only [hx]) hs
  have ha := k186_abel_residual_certified hRH hx k186_abel_square_le
  have hl := k186_finite_loss_le_envelope hRH k186_h30_charge_le (L₀ + s) x
  dsimp only [k186FiniteGap, k186FiniteForward]
  dsimp only [L₀] at ht hl
  rw [mul_add, ← mul_assoc, mul_comm s (3 / 8), mul_comm s 2] at hm
  linarith only [ht, hm, ha, hl]

end PseudoPrime.PrimeTestBounds.MillerRabin
