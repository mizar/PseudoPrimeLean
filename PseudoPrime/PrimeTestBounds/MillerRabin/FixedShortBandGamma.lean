/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandModulus

/-! # Spatial gamma terms from the main row and two central values -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The common constant multiplying the value at the origin in the
spatial formula for a compact even test. -/
noncomputable def bandBaseline : ℝ :=
  (Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi

/-- Spatial gamma expansion for regular tests with a linear modulus.
The convergence statement allows addition before passing to sums. -/
theorem BandRegular.gamma_sum {f : ℝ → ℝ} {R : ℝ} (hf : BandRegular f R)
    (hm : BandModulus f) :
    HasSum (fun j ↦ bandDelta f (gridGammaRate j))
      (compactEvenGamma f - bandBaseline * f 0) := by
  obtain ⟨h, K, hk, hd⟩ := hf
  rw [compactEvenGamma, spline_gamma_pair_re_spatial h.2.2.1 h.2.1
    (Complex.ofRealCLM.integrable_comp h.integrable) hk hd, bandBaseline,
    add_sub_cancel_left]
  exact h.delta_sum hm

/-- Real linearity of the gamma term follows by adding the absolutely
convergent centered terms and then restoring the common baseline. -/
theorem BandRegular.gamma_linear {f g : ℝ → ℝ} {R : ℝ} (hf : BandRegular f R)
    (hg : BandRegular g R) (hm : BandModulus f) (hn : BandModulus g) (c d : ℝ) :
    compactEvenGamma (fun x ↦ c * f x + d * g x) =
      c * compactEvenGamma f + d * compactEvenGamma g := by
  have hl := (hf.linear hg c d).gamma_sum (hm.linear hn c d)
  have hr := ((hf.gamma_sum hm).mul_left c).add ((hg.gamma_sum hn).mul_left d)
  have he := hl.unique (hr.congr_fun fun j ↦ hf.1.delta_linear hg.1 c d (gridGammaRate j))
  linarith only [he]

/-- Apply the centered recurrence twice to the main gamma term.
The auxiliary solution data enter only through the two values at zero. -/
noncomputable def bandGammaTerm (w : ShortRow) (a c d : ℝ) (j : ℕ) : ℝ :=
  let u := bandSolve w.mainTest a 16
  let v := bandSolve u a 16
  let r := gridGammaRate j
  let z := r ^ 2 + a ^ 2
  let m := gridGammaTerm (w.s * w.n) w.fine j
  let h := (m + 2 * (a ^ 2 * u 0 - 1) / r) / z
  let k := (h + 2 * (a ^ 2 * v 0 - u 0) / r) / z
  c * k + (-d) * h

/-- For a positive spectral zero, the auxiliary term is the centered
Laplace term of the correction. The two zero moments follow from
the main transform and its nonnegativity. -/
theorem ShortRow.Valid.gamma_response {w : ShortRow} (hw : w.Valid)
    (hl : w.s * w.n = 1600) {a : ℝ} (ha : 0 < a)
    (hz : (splineAngularFourier w.mainTest a).re = 0) (c d : ℝ) :
    let b := bandCorrection w.mainTest a c d
    BandRegular b 16 ∧ BandModulus b ∧
      ∀ j, bandDelta b (gridGammaRate j) = bandGammaTerm w a c d j := by
  obtain ⟨hf, hf0, hk⟩ := hw.band_main hl
  rw [hf.1.cosine] at hz
  have h0 := (mul_eq_zero.mp hz).resolve_left two_ne_zero
  have h1 := hf.1.next_zero ha hk h0
  have hu := hf.1.regular_solve ha.ne' h0
  have hv := hu.1.regular_solve ha.ne' h1
  have hm := hf.1.solve_modulus ha.ne' h0
  have hn := hu.1.solve_modulus ha.ne' h1
  refine ⟨hv.linear hu c (-d), hn.linear hm c (-d), ?_⟩
  intro j
  have hr : 0 < gridGammaRate j := add_pos_of_pos_of_nonneg (by norm_num only)
    (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
  unfold bandCorrection bandResponse
  rw [hv.1.delta_linear hu.1, hu.1.delta_solve ha.ne' h1 hr, hf.1.delta_solve ha.ne' h0 hr,
    hw.delta_main hl, hf0]
  rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
