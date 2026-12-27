/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRaySieveCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A constant-size one-integral error at the square-root scale -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For L ≥ 60 the contribution x L² divided by the sieve
denominator at L−7 is at most (4L+21.9)x for x ≥ 0. The denominator
simplifies to (L−5)/4 and the remaining comparison is linear in L. -/
private theorem ray_sieve_main {x L : ℝ} (hx : 0 ≤ x) (hl : 60 ≤ L) :
    L ^ 2 * (x / ((1 / 4 + 0.5 / (L - 7)) * (L - 7))) ≤ (4 * L + 21.9) * x := by
  have he : (1 / 4 + 0.5 / (L - 7)) * (L - 7) = (L - 5) / 4 := by
    rw [add_mul, div_mul_cancel₀ _ (by linarith only [hl] : L - 7 ≠ 0)]
    ring
  rw [he, ← mul_div_assoc, div_le_iff₀ (by linarith only [hl] : 0 < (L - 5) / 4)]
  linarith only [mul_le_mul_of_nonneg_right hl hx, hx]

/-- On the logarithmic ray L ≥ 60 the estimate X ≥ 2¹⁹ L⁴ more
than suffices for 4L+31 ≤ X/10. This takes care of the difference
between X−1 and X in the denominator of the normalized width. -/
private theorem ray_sieve_room {X L : ℝ} (hl : 60 ≤ L) (he : 524288 * L ^ 4 ≤ X) :
    4 * L + 31 ≤ X / 10 := by
  have hl1 : 1 ≤ L := by linarith only [hl]
  have hm := mul_le_mul_of_nonneg_right (one_le_pow₀ hl1 : 1 ≤ L ^ 3) (zero_le_one.trans hl1)
  linarith only [hl, hm, he]

/-- At every x ≥ exp(60) take T = √x and u = log x−7. The normalized
right bracket from the sieve has total width at most 4+31/log x.
After clearing the positive denominators, combine the two cost
bounds with the allowance for the change from √x−1 to √x. -/
theorem psi_ray_sieve_width_le {x : ℝ} (hx : Real.exp 60 ≤ x) :
    psiRaySieveWidth (Real.log x - 7) (Real.sqrt x) x ≤ 4 + 31 / Real.log x := by
  obtain ⟨hl, hg, he⟩ := psi_ray_threshold hx
  have hp := (Real.exp_pos _).trans_le hx
  have hX := Real.sqrt_pos.mpr hp
  have h0 : 0 < Real.log x := by linarith only [hl]
  have hn : 0 < Real.sqrt x - 1 := by linarith only [hg]
  have hi := ray_sieve_main hp.le hl
  have hc := mul_le_mul_of_nonneg_left (ray_sieve_cost_le hx) hX.le
  have hr := mul_le_mul_of_nonneg_right (ray_sieve_room hl he) hX.le
  have hh : 4 + 31 / Real.log x = (4 * Real.log x + 31) / Real.log x := by
    rw [add_div, mul_div_cancel_right₀ _ h0.ne']
  rw [psiRaySieveWidth, hh, div_le_div_iff₀ (mul_pos hX hn) h0]
  linarith only [hi, hc, hr, congrArg (fun t => (4 * Real.log x + 21.9) * t) (Real.sq_sqrt hp.le)]

/-- For all real x ≥ exp(60) the signed normalized Chebyshev error
differs from the sieve-centered right integral at T = √x by at most
2+15.5/log x. Use b = 65/64, u = log x−7, the interval sieve and
the explicit width. There is no upper endpoint or zero hypothesis. -/
theorem psi_ray_sieve_close {x : ℝ} (hx : Real.exp 60 ≤ x) :
    |(Chebyshev.psi x - x) / Real.sqrt x -
          psiRaySieveCenter (Real.log x - 7) (65 / 64) (Real.sqrt x) x| ≤
      2 + 15.5 / Real.log x := by
  obtain ⟨hl, hg, _⟩ := psi_ray_threshold hx
  have h3 : 3 ≤ x := by linarith only [Real.add_one_le_exp 60, hx]
  have hu : 43 ≤ Real.log x - 7 := by linarith only [hl]
  have hb : (1 : ℝ) < 65 / 64 := by norm_num only
  have hT : 2 * (65 / 64) - 1 < Real.sqrt x := by linarith only [hg]
  have hm := psi_ray_sieve_error hu h3 (by linarith only [hl]) hb hT
  exact
    hm.trans
      ((div_le_div_of_nonneg_right (psi_ray_sieve_width_le hx) zero_le_two).trans
        (le_of_eq (by ring)))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
