/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
public import PseudoPrime.PrimeTestBounds.MillerRabin.PrimePairLocalData
public import PseudoPrime.LLS.PaperStatements.EndpointPointwise
import PseudoPrime.PrimeTestBounds.MillerRabin.LocalEvenWitness
import PseudoPrime.NumberTheory.UnitPowerKernelProperness

/-! # Local pointwise Miller–Rabin witnesses at small radii -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, a positive local pointwise gap supplies a prime rejecting witness.
Pull back a nontrivial quotient character of the proper subgroup containing the
passing residues. The passing base `n - 1` makes this character even. -/
theorem exists_prime_reject_local_pointwise {n q : ℕ} [NeZero q] (hn : 1 < n) (ho : Odd n)
    (hqn : q ∣ n) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤)
    (hpass :
      ∀ a : ℕ,
        PrimeTest.StrongMillerRabinPass n (a : ZMod n) →
          ∃ u : (ZMod q)ˣ, u ∈ H ∧ (u : ZMod q) = (a : ZMod q))
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {y : ℝ} (hy : 2 ≤ y)
    (hgap :
      0 < LLS.PaperStatements.endpointPointwiseGap (Real.log q) (2096 / 1831) y (Real.log y)) :
    HasRejectingPrime n (y ^ 2) := by
  have : H.Normal := H.normal_of_isMulCommutative
  have : Nontrivial ((ZMod q)ˣ ⧸ H) := QuotientGroup.nontrivial_iff.mpr hH
  obtain ⟨x, hx⟩ := exists_ne (1 : (ZMod q)ˣ ⧸ H)
  obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity ((ZMod q)ˣ ⧸ H) ℂ hx
  have he : (LLS.pullbackCharacter χ).Even := by
    change (LLS.pullbackCharacter χ) (-1) = 1
    simpa only [Units.val_neg, Units.val_one] using
      LLS.pullbackCharacter_eq_one_of_mem χ (neg_one_mem_of_local_pass hn ho hqn H hpass)
  obtain ⟨p, hp, hb, hv⟩ :=
    LLS.PaperStatements.pointwise_ne_one_prime (LLS.pullbackCharacter χ)
      (LLS.pullbackCharacter_ne_one_of_ne_one χ hχ) he hGRH hy hgap
  refine ⟨p, hp, hb, ?_⟩
  intro hpassing
  obtain ⟨u, hu, heq⟩ := hpass p hpassing
  exact hv (heq ▸ LLS.pullbackCharacter_eq_one_of_mem χ hu)

/-- A two-prime divisor below the certified local logarithmic level gives a prime
rejecting witness at a radius at least two. The prime three is a direct witness in
the exceptional case, and antitonicity transfers the certified gap otherwise. -/
theorem exists_prime_reject_pair_pointwise {n p q : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hq : q.Prime) (hpq : p * q ∣ n) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {A y : ℝ} (hy : 2 ≤ y) (hA : Real.log ((p * q : ℕ) : ℝ) ≤ A)
    (hgap : 0 < LLS.PaperStatements.endpointPointwiseGap A (2096 / 1831) y (Real.log y)) :
    HasRejectingPrime n (y ^ 2) := by
  rcases prime_pair_local_data hn ho hp hq hpq with hthree | ⟨m, hm, hmn, hmpq, H, hH, hpass⟩
  · have hb : (3 : ℝ) ≤ (2 : ℝ) ^ 2 := by norm_num only
    exact
      ⟨3, Nat.prime_three, hb.trans (pow_le_pow_left₀ (by norm_num only) hy 2),
        PrimeTest.strongMillerRabinPass_not_of_prime_dvd hn ho Nat.prime_three hthree⟩
  · let : NeZero m := ⟨Nat.ne_of_gt hm⟩
    have hlevel := (Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmpq)).trans hA
    have hy₁ : 1 ≤ y := (by norm_num only : (1 : ℝ) ≤ 2).trans hy
    exact
      exists_prime_reject_local_pointwise hn ho hmn H hH hpass hg hy
        (hgap.trans_le
          (LLS.PaperStatements.endpointPointwiseGap_antitone hy₁ (Real.log_nonneg hy₁) hlevel))

/-- For a product of ordered distinct primes, the larger factor supplies a proper
local Fermat kernel. A certified pointwise gap at its logarithm gives a prime
rejecting witness through the squared radius. -/
theorem exists_prime_reject_semi_pointwise {n p q : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hq : q.Prime) (horder : p < q) (hprod : n = p * q)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {y : ℝ} (hy : 2 ≤ y)
    (hgap :
      0 < LLS.PaperStatements.endpointPointwiseGap (Real.log q) (2096 / 1831) y (Real.log y)) :
    HasRejectingPrime n (y ^ 2) := by
  let : NeZero q := ⟨hq.ne_zero⟩
  let : Fact q.Prime := ⟨hq⟩
  have hd : q ∣ n := hprod ▸ dvd_mul_left q p
  have hbad : ¬q - 1 ∣ n - 1 :=
    hprod ▸ NumberTheory.not_sub_one_dvd_prime_mul_sub_one_of_lt hp hq horder
  let H := (powMonoidHom (n - 1) : (ZMod q)ˣ →* (ZMod q)ˣ).ker
  exact
    exists_prime_reject_local_pointwise hn ho hd H
      (NumberTheory.local_prime_powerKernel_ne_top_of_not_dvd hbad)
      (fun _ h ↦ PrimeTest.strongMR_local_divisorKernel hn ho hd h) hg hy hgap

end PseudoPrime.PrimeTestBounds.MillerRabin
