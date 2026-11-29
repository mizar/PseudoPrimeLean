/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogPrefixes
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorB22
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorB22Anchors
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN22A
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN22AAnchors
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN22B
import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorN22BAnchors

/-! # Coefficient 0.22 for nonuniform triples through log 90 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A single interval uses the local anchors below the Fermat index threshold
and the width-five comparison above it. -/
private theorem width5_band {J : ℕ} {l u : ℚ}
    (hsmall : IndexAnchorOn J (5863 / 12500) (l : ℝ) (u : ℝ))
    (hlarge :
      ∀ {n : ℕ} [NeZero n],
        1 < n →
          Odd n →
          J ≤ (PrimeTest.fermatSubgroup n).index →
          AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis →
          Real.log n ∈ Set.Icc (l : ℝ) (u : ℝ) →
          HasRejectingPrime n ((11 / 50 : ℝ) * Real.log n ^ 2)) :
    BoundOn (fun n ↦ ¬UniformKorseltTriple n) (11 / 50) l u := by
  intro n hn ho hc hu hg hl hr
  let : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hn)⟩
  have h : HasRejectingPrime n ((11 / 50 : ℝ) * Real.log n ^ 2) := by
    rcases le_total (PrimeTest.fermatSubgroup n).index J with hi | hi
    · exact
        (show HasRejectingPrime n (((5863 / 12500 : ℝ) * Real.log n) ^ 2) from
              hsmall n hn ho hc hu hg hl hr hi).mono
          (by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _))
    · exact hlarge hn ho hi hg ⟨hl, hr⟩
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- Under GRH, the three checked width-five bands give a rejecting prime at
coefficient `11/50` for every odd non-UKT composite with log in `[46.6, 90]`. -/
public theorem bound_nonukt_466_to90 :
    BoundOn (fun n ↦ ¬UniformKorseltTriple n) (11 / 50) (233 / 5) 90 := by
  have h₁ :=
    width5_band (l := 233 / 5) (u := 55)
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using interior_b22_anchors)
      (by
        simpa only [HasRejectingPrime, Rat.cast_div, Rat.cast_ofNat] using @exists_reject_b22_large)
  have h₂ :=
    width5_band (l := 55) (u := 75) (by simpa only [Rat.cast_ofNat] using interior_n22a_anchors)
      (by simpa only [HasRejectingPrime, Rat.cast_ofNat] using @exists_reject_n22a_large)
  have h₃ :=
    width5_band (l := 75) (u := 90) (by simpa only [Rat.cast_ofNat] using interior_n22b_anchors)
      (by simpa only [HasRejectingPrime, Rat.cast_ofNat] using @exists_reject_n22b_large)
  exact (h₁.join h₂ le_rfl).join h₃ le_rfl

/-- For squarefree nonuniform triples, join the established log-46.6 prefix
to the width-five bands at coefficient `11/50`. -/
public theorem three_nonukt_8_to90 : BoundOn ThreeNonUKT (11 / 50) 8 90 := by
  apply
    (half_log_prefix_466.2.weaken (by norm_num only : (21 / 100 : ℚ) ≤ 11 / 50)).join (d := 233 / 5)
      ?_ le_rfl
  intro n hn ho hc htype hg hl hr
  exact bound_nonukt_466_to90 n hn ho hc htype.2.2 hg hl hr

end PseudoPrime.PrimeTestBounds.MillerRabin
