/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterJointElementary

/-! # Primitive for a square-root Chebyshev error -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- An antiderivative for the width-eight Abel weight times t − η√t,
with z fixed at the logarithm of the radius. -/
@[expose]
public noncomputable def interiorPsiPrimitive (z η t : ℝ) : ℝ :=
  2 * Real.sqrt t * (26 - z - Real.log t / 2) - η * ((25 - z) * Real.log t - (Real.log t) ^ 2 / 4)

/-- Differentiation gives the Abel integrand with square-root error at a
positive input. The main term uses the existing power-log primitive. -/
private theorem interior_psi_deriv {z η t : ℝ} (ht : 0 < t) :
    HasDerivAt (interiorPsiPrimitive z η)
      ((t ^ (-3 / 2 : ℝ) * (25 - z - Real.log t / 2)) * (t - η * Real.sqrt t)) t := by
  have h1 := quarter_joint_power_deriv (a := (24 - z) / 2) (r := 1 / 2) ht (by norm_num only)
  have hlog := Real.hasDerivAt_log ht.ne'
  have h2 := (hlog.const_mul (25 - z)).sub ((hlog.pow 2).div_const 4)
  have h := h1.sub (h2.const_mul η)
  convert h using 1
  · funext x
    simp only [interiorPsiPrimitive, Real.sqrt_eq_rpow, Pi.sub_apply, Pi.pow_apply]
    ring
  · rw [Real.sqrt_eq_rpow]
    have hmain := Real.rpow_add ht (-3 / 2) 1
    have herr := Real.rpow_add ht (-3 / 2) (1 / 2)
    norm_num only [Real.rpow_one, neg_div] at hmain herr ⊢
    rw [Real.rpow_neg_one] at herr
    calc
      _ =
          (t ^ (-3 / 2 : ℝ) * t) * (25 - z - Real.log t / 2) -
            η * (t ^ (-3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) * (25 - z - Real.log t / 2) :=
        by
        norm_num only [neg_div]
        ring
      _ = _ := by
        norm_num only [neg_div]; rw [hmain, herr]; ring

/-- The weighted square-root lower bound integrates to the difference of the
primitive at positive endpoints. This evaluates the lower estimate for ψ. -/
public theorem interior_psi_integral_eq {z η u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (∫ t in u..v, (t ^ (-3 / 2 : ℝ) * (25 - z - Real.log t / 2)) * (t - η * Real.sqrt t)) =
      interiorPsiPrimitive z η v - interiorPsiPrimitive z η u := by
  have hd {t : ℝ} (ht : t ∈ Set.uIcc u v) : 0 < t := by
    rw [Set.uIcc_of_le huv] at ht
    exact hu.trans_le ht.1
  have hc :
    ContinuousOn
      (fun t : ℝ ↦ (t ^ (-3 / 2 : ℝ) * (25 - z - Real.log t / 2)) * (t - η * Real.sqrt t))
      (Set.uIcc u v) := by
    intro t ht
    have hpow := Real.continuousAt_rpow_const t (-3 / 2) (Or.inl (hd ht).ne')
    have hlog := Real.continuousAt_log (hd ht).ne'
    have hroot : ContinuousAt Real.sqrt t := Real.continuous_sqrt.continuousAt
    exact
      ((hpow.mul (continuousAt_const.sub (hlog.div_const 2))).mul
          (continuousAt_id.sub (hroot.const_mul η))).continuousWithinAt
  exact
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ ht ↦ interior_psi_deriv (hd ht))
      hc.intervalIntegrable

/-- Evaluate the comparison integral for the width-`a` Abel weight on
a positive interval. A translation of the log parameter gives the primitive. -/
public theorem interior_width_integral_eq {a z η u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (∫ t in u..v, (t ^ (-3 / 2 : ℝ) * (3 * a + 1 - z - Real.log t / 2)) *
      (t - η * Real.sqrt t)) =
      interiorPsiPrimitive (z + 24 - 3 * a) η v -
        interiorPsiPrimitive (z + 24 - 3 * a) η u := by
  have he : (25 : ℝ) - (z + 24 - 3 * a) = 3 * a + 1 - z := by ring
  simpa only [he] using interior_psi_integral_eq (z := z + 24 - 3 * a) (η := η) hu huv

end PseudoPrime.PrimeTestBounds.MillerRabin
