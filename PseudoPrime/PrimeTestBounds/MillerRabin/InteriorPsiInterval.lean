/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorPsiWitness
public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorPsiGap
public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor

/-! # Applying an index gap and local anchors on a logarithmic interval -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The finite Chebyshev supply, positive scalar gap and local anchor
together certify a nonuniform witness throughout a logarithmic interval. -/
public theorem exists_reject_on_psi_interval {J : ℕ} {s u v c η : ℝ} (hJ : 1 ≤ J) (hs : 0 < s)
    (hu0 : 0 < u) (hc₀ : s ^ 2 ≤ c) (hX : 17 ≤ (s * u) ^ 2) (hlog : Real.log ((s * v) ^ 2) ≤ 16)
    (hψ : ∀ t ∈ Set.Icc (17 : ℝ) ((s * v) ^ 2), t - η * Real.sqrt t ≤ Chebyshev.psi t)
    (hgap : ∀ r ∈ Set.Icc (s * u) (s * v), 0 < interiorPsiGap η s J r) (hanchor : IndexOn J s u v)
    {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime) (hu : ¬UniformKorseltTriple n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hL : u ≤ Real.log n)
    (hU : Real.log n ≤ v) : HasRejectingPrime n (c * Real.log n ^ 2) := by
  let : NeZero n := ⟨Nat.ne_zero_of_lt (Nat.zero_lt_of_lt hn)⟩
  have hlo := mul_le_mul_of_nonneg_left hL hs.le
  have hhi := mul_le_mul_of_nonneg_left hU hs.le
  have hr := (mul_pos hs hu0).trans_le hlo
  have hp : HasRejectingPrime n ((s * Real.log n) ^ 2) := by
    by_cases hi : (PrimeTest.fermatSubgroup n).index ≤ J
    · exact hanchor n hn ho hc hu hg hL hU hi
    · have hi' : J ≤ (PrimeTest.fermatSubgroup n).index := Nat.le_of_lt (Nat.lt_of_not_ge hi)
      have hpow := pow_le_pow_left₀ hr.le hhi 2
      have h17 := hX.trans (pow_le_pow_left₀ (mul_pos hs hu0).le hlo 2)
      have hlog' := (Real.log_le_log (sq_pos_of_pos hr) hpow).trans hlog
      have h := hgap _ ⟨hlo, hhi⟩
      unfold interiorPsiGap at h
      rw [show
          (32 - 2 * Real.log (s * Real.log n)) * (s * Real.log n) / s =
            (32 - 2 * Real.log (s * Real.log n)) * Real.log n
          by rw [mul_div_assoc, mul_div_cancel_left₀ _ hs.ne']] at h
      exact
        exists_reject_of_psi_gap hn ho hJ hi' hg hr h17 hlog'
          (fun t ht ↦ hψ t ⟨ht.1, ht.2.trans hpow⟩) (by linarith only [h])
  rw [mul_pow] at hp
  exact hp.mono (mul_le_mul_of_nonneg_right hc₀ (sq_nonneg _))

end PseudoPrime.PrimeTestBounds.MillerRabin
