/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorRhGap
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor
public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime

/-! # Nonuniform witnesses from a retained-term RH gap -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A positive RH scalar gap and a small-index anchor give a nonuniform
witness throughout a logarithmic interval. The proof uses no finite ψ input. -/
public theorem exists_reject_on_rh_interval {J : ℕ} {s u v c : ℝ} (hJ : 1 ≤ J) (hs : 0 < s)
    (hc₀ : s ^ 2 ≤ c) (hX : 4 ≤ s * u) (hlog : Real.log ((s * v) ^ 2) ≤ 16)
    (hgap : ∀ r ∈ Set.Icc (s * u) (s * v), 0 < interiorRhGap s J r) (hanchor : IndexOn J s u v)
    {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime) (hu : ¬UniformKorseltTriple n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hL : u ≤ Real.log n)
    (hU : Real.log n ≤ v) : HasRejectingPrime n (c * Real.log n ^ 2) := by
  let : NeZero n := ⟨Nat.ne_zero_of_lt (Nat.zero_lt_of_lt hn)⟩
  have hlo := mul_le_mul_of_nonneg_left hL hs.le
  have hhi := mul_le_mul_of_nonneg_left hU hs.le
  have h4 := hX.trans hlo
  have hr : 0 < s * Real.log n := by linarith only [h4]
  have hp : HasRejectingPrime n ((s * Real.log n) ^ 2) := by
    by_cases hi : (PrimeTest.fermatSubgroup n).index ≤ J
    · exact hanchor n hn ho hc hu hg hL hU hi
    · have hi' : J ≤ (PrimeTest.fermatSubgroup n).index := Nat.le_of_lt (Nat.lt_of_not_ge hi)
      have hpow := pow_le_pow_left₀ hr.le hhi 2
      have hlog' := (Real.log_le_log (sq_pos_of_pos hr) hpow).trans hlog
      have h := hgap _ ⟨hlo, hhi⟩
      unfold interiorRhGap at h
      rw [show
          (32 - 2 * Real.log (s * Real.log n)) * (s * Real.log n) / s =
            (32 - 2 * Real.log (s * Real.log n)) * Real.log n
          by rw [mul_div_assoc, mul_div_cancel_left₀ _ hs.ne']] at h
      exact exists_reject_of_rh_gap hn ho hJ hi' hg h4 hlog' (by linarith only [h])
  rw [mul_pow] at hp
  exact hp.mono (mul_le_mul_of_nonneg_right hc₀ (sq_nonneg _))

end PseudoPrime.PrimeTestBounds.MillerRabin
