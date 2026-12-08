/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FourLowCoefficient
public import PseudoPrime.PrimeTestBounds.MillerRabin.ThreeLowCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.LocalEvenNumerics

/-! # Half-logarithm factor classes at coefficient 0.16 through logarithm 24.5 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- On [20, 32], both terms in the radius-eight maximum are at most
two fifths of the input logarithm. Squaring gives the coefficient 0.16. -/
private theorem half_shift_sq_le {L : ℝ} (ha : 20 ≤ L) (hb : L ≤ 32) :
    (max 8 (L / 2 - 324969 / 100000)) ^ 2 ≤ (4 / 25 : ℝ) * L ^ 2 := by
  have hr : max 8 (L / 2 - 324969 / 100000) ≤ (2 / 5) * L :=
    max_le (by linarith only [ha]) (by linarith only [hb])
  have hs := pow_le_pow_left₀ ((by norm_num only : (0 : ℝ) ≤ 8).trans (le_max_left _ _)) hr 2
  exact hs.trans_eq (by ring)

/-- Under GRH, a half-logarithm passing subgroup gives the claimed coefficient
on [20, 32]. When three divides the input it supplies the rejecting base directly. -/
private theorem half_log_bound_to_32 {T : ℕ → Prop}
    (shape : ∀ {n}, 1 < n → Odd n → T n → 3 ∣ n ∨ HalfLogPassData n) :
    BoundOn T (4 / 25) 20 32 := by
  intro n hn ho _ ht hg ha hb
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at ha hb ⊢
  rcases shape hn ho ht with hd | ⟨m, hm, hd, hl, H, hH, hpass⟩
  · have hs := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 20) ha 2
    exact
      ⟨3, Nat.prime_three, by nlinarith only [hs],
        PrimeTest.strongMillerRabinPass_not_of_prime_dvd hn ho Nat.prime_three hd⟩
  · let : NeZero m := ⟨Nat.ne_of_gt hm⟩
    exact
      HasRejectingPrime.mono (exists_prime_reject_local_eight hn ho hd H hH hpass hg hl)
        (half_shift_sq_le ha hb)

/-- Join the local cells and radius-eight shift for inputs with at least
four prime factors, giving coefficient 0.16 over [8, 24.5]. -/
public theorem four_bound_eight_to_245 : BoundOn FourFactors (4 / 25) 8 (49 / 2) := by
  exact
    four_bound_eight_to_twenty.join
      ((half_log_bound_to_32 four_half_log).restrict le_rfl (by norm_num only)) le_rfl

/-- Join the local cells and radius-eight shift for the nonuniform squarefree
three-factor class, giving coefficient 0.16 over [8, 24.5]. -/
public theorem three_bound_eight_to_245 : BoundOn ThreeNonUKT (4 / 25) 8 (49 / 2) := by
  exact
    three_nonuniform_8_to20.join
      ((half_log_bound_to_32 three_nonuniform_half_log).restrict le_rfl (by norm_num only)) le_rfl

/-- The four-factor class retains coefficient 0.16 through logarithm 32
using the radius-eight correction above its initial interval. -/
public theorem four_bound_eight_to_32 : BoundOn FourFactors (4 / 25) 8 32 := by
  exact four_bound_eight_to_twenty.join (half_log_bound_to_32 four_half_log) le_rfl

/-- The nonuniform three-factor class retains coefficient 0.16 through
logarithm 32 using the radius-eight correction above its initial interval. -/
public theorem three_bound_eight_to_32 : BoundOn ThreeNonUKT (4 / 25) 8 32 := by
  exact three_nonuniform_8_to20.join (half_log_bound_to_32 three_nonuniform_half_log) le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
