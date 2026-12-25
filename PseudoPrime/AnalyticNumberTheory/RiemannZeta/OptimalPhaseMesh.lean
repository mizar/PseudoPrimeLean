/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroHeadPhaseInterpolation

/-! # Exact sampled phase on a uniform mesh -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The complex contribution of a zero with ordinate r at height v,
before adding its conjugate. -/
@[expose]
noncomputable def phaseWave (r v : ℝ) : ℂ :=
  Complex.exp ((↑(r * v) : ℂ) * Complex.I) / ((↑(1 / 2 : ℝ) : ℂ) + r * Complex.I)

/-- A shift of one mesh spacing rotates the column by the angle rh. -/
private theorem phase_wave_step (r v h : ℝ) :
    phaseWave r (v + h) = Complex.exp (↑(r * h) * Complex.I) * phaseWave r v := by
  rw [phaseWave, phaseWave, mul_add, add_comm (r * v), Complex.ofReal_add, add_mul, Complex.exp_add,
    mul_div_assoc]

/-- Interpolation between consecutive uniform samples costs at
most D h² / 8 on the whole closed interval including the final node. -/
theorem phase_mesh_interpolate {m N : ℕ} {a h D C : ℝ} {g : Fin m → ℝ} (hh : 0 < h) (hd : 0 ≤ D)
    (hg : 2 * ∑ i, |g i| ≤ D) (hs : ∀ k : ℕ, k ≤ N → |zeroHeadPhase g (a + k * h)| ≤ C) {v : ℝ}
    (hv : v ∈ Set.Icc a (a + N * h)) : |zeroHeadPhase g v| ≤ C + D * h ^ 2 / 8 := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, Set.mem_Icc] at hv
    have he := hs 0 le_rfl
    rw [Nat.cast_zero, zero_mul, add_zero, hv.1.antisymm hv.2] at he
    exact
      he.trans
        (le_add_of_nonneg_right (div_nonneg (mul_nonneg hd (sq_nonneg _)) (by norm_num only)))
  | succ n ih =>
    rcases le_total v (a + n * h) with ht | ht
    · exact ih (fun k hk ↦ hs k (Nat.le_succ_of_le hk)) ⟨hv.1, ht⟩
    have he : a + ↑(n + 1) * h - (a + n * h) = h := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    have hl := sub_pos.mp (he.symm ▸ hh : 0 < a + ↑(n + 1) * h - (a + n * h))
    exact
      (phase_le_of_endpoint_bounds g hl hd hg (hs n (Nat.le_succ _)) (hs (n + 1) le_rfl)
            ⟨ht, hv.2⟩).trans_eq
        (by rw [he])

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
