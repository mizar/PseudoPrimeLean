/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandRegular

/-! # Cancelling the double zero in the unit band -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The inner estimate written solely in terms of the original
spectrum. Clearing the squared offset removes all quotients. -/
def BandInner (f : ℝ → ℝ) (ρ c d : ℝ) : Prop :=
  ∀ t : ℝ,
    t ^ 2 < 1 →
      let w := t ^ 2 - ρ
      let k := (splineAngularFourier f t).re
      |(c + d * w) * k - w ^ 2| ≤ w ^ 2 * k

private theorem away_from (t b : ℝ) : ∀ᶠ x in nhdsWithin t (Set.Ioi t), x ≠ b := by
  by_cases ht : t = b
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact ht ▸ (show t < x from hx).ne'
  exact eventually_ne_nhdsWithin ht

private theorem cancel_inner {k p w c d : ℝ} (hw : w ≠ 0) (hk : 0 ≤ k) (he : k = w ^ 2 * p)
    (hi : |(c + d * w) * k - w ^ 2| ≤ w ^ 2 * k) : 0 ≤ p ∧ |(c + d * w) * p - 1| ≤ k := by
  have hp := sq_pos_of_ne_zero hw
  refine ⟨nonneg_of_mul_nonneg_right (he ▸ hk) hp, ?_⟩
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp,
    show w ^ 2 * ((c + d * w) * p - 1) = (c + d * w) * k - w ^ 2 by
      rw [he]; ring]
  exact hi

/-- The cleared inner comparison controls the second solution on the
entire unit band. Approach each frequency from the right, avoiding
both roots of the squared frequency offset. -/
theorem BandInner.cancel {f u v : ℝ → ℝ} {a c d : ℝ} (h : BandInner f (a ^ 2) c d)
    (hf : MeasureTheory.Integrable f) (hu : BandEquation f u (a ^ 2))
    (hv : BandEquation u v (a ^ 2)) (hk : ∀ t, 0 ≤ (splineAngularFourier f t).re) (t : ℝ)
    (ht : t ^ 2 < 1) :
    let w := t ^ 2 - a ^ 2
    let p := (splineAngularFourier v t).re
    0 ≤ p ∧ |(c + d * w) * p - 1| ≤ w ^ 2 * p := by
  let k := fun x ↦ (splineAngularFourier f x).re
  let p := fun x ↦ (splineAngularFourier v x).re
  let e := fun x : ℝ ↦ |(c + d * (x ^ 2 - a ^ 2)) * p x - 1|
  have hp : Continuous p := angular_re_continuous hv.integrals.1
  have hc : Continuous e :=
    (((continuous_const.add (continuous_const.mul ((continuous_id.pow 2).sub continuous_const))).mul
            hp).sub
        continuous_const).abs
  have he (x : ℝ) := (band_response_transform hf hu hv c d x).1
  have hb : ∀ᶠ x in nhdsWithin t (Set.Ioi t), 0 ≤ p x ∧ e x ≤ k x := by
    have ht' := (continuous_id.pow 2).continuousAt.eventually (gt_mem_nhds ht)
    filter_upwards [away_from t a, away_from t (-a), ht'.filter_mono nhdsWithin_le_nhds] with x hx
      hy hx'
    have hn : x ^ 2 - a ^ 2 ≠ 0 :=
      sub_ne_zero.mpr fun hq ↦ (sq_eq_sq_iff_eq_or_eq_neg.mp hq).elim hx hy
    exact cancel_inner hn (hk x) (he x) (h x hx')
  dsimp only
  rw [← he t]
  exact
    ⟨ge_of_tendsto hp.continuousWithinAt.tendsto (hb.mono fun _ h' ↦ h'.1),
      le_of_tendsto_of_tendsto hc.continuousWithinAt.tendsto
        (angular_re_continuous hf).continuousWithinAt.tendsto (hb.mono fun _ h' ↦ h'.2)⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
