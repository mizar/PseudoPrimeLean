/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalPointwiseWitness
public import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogPassData
import PseudoPrime.LLS.PaperStatements.EndpointLowPrime
public import PseudoPrime.LLS.PaperStatements.EndpointLowPrimeTight
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalEvenWitness
import PseudoPrime.NumberTheory.UnitPowerKernelProperness

/-! # The first three fixed prime cutoffs for two-prime divisors -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- If every prime below the next threshold is at most the chosen bound,
round an existing witness below that threshold down to the bound. -/
private theorem witness_below_threshold {n bound next : ℕ} {x : ℝ} (h : HasRejectingPrime n x)
    (hnext : x < (next : ℝ)) (hprimes : ∀ r : Fin next, r.val.Prime → r.val ≤ bound) :
    HasRejectingPrime n bound := by
  obtain ⟨r, hr, hbound, hreject⟩ := h
  have hlt : r < next := Nat.cast_lt.mp (hbound.trans_lt hnext)
  exact ⟨r, hr, Nat.cast_le.mpr (hprimes ⟨r, hlt⟩ hr), hreject⟩

/-- A local pointwise gap with certified prime rounding gives a rejecting
witness for the original input. The proper subgroup certificate supplies all
the passing images at the positive local divisor. -/
theorem local_pointwise_cap {n m bound next : ℕ} (hn : 1 < n) (ho : Odd n) (hm : 0 < m) (hd : m ∣ n)
    (hs : ProperPassSubgroup n m) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {y : ℝ} (hy : 2 ≤ y)
    (hgap : 0 < LLS.PaperStatements.endpointPointwiseGap (Real.log m) (2096 / 1831) y (Real.log y))
    (hnext : y ^ 2 < (next : ℝ)) (hprimes : ∀ r : Fin next, r.val.Prime → r.val ≤ bound) :
    HasRejectingPrime n bound := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨H, hH, hpass⟩ := hs
  exact
    witness_below_threshold (exists_prime_reject_local_pointwise hn ho hd H hH hpass hg hy hgap)
      hnext hprimes

/-- Round the pointwise witness supplied by a two-prime divisor. -/
private theorem pair_pointwise_cap {n p q bound next : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hq : q.Prime) (hpq : p * q ∣ n) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {A y : ℝ} (hy : 2 ≤ y) (hA : Real.log ((p * q : ℕ) : ℝ) ≤ A)
    (hgap : 0 < LLS.PaperStatements.endpointPointwiseGap A (2096 / 1831) y (Real.log y))
    (hnext : y ^ 2 < (next : ℝ)) (hprimes : ∀ r : Fin next, r.val.Prime → r.val ≤ bound) :
    HasRejectingPrime n bound := by
  exact
    witness_below_threshold (exists_prime_reject_pair_pointwise hn ho hp hq hpq hg hy hA hgap) hnext
      hprimes

private theorem gap_at_log {A y z : ℝ} (hy : 1 ≤ y) (h0 : 0 ≤ z) (hz : z ≤ Real.log y)
    (ha : 0 ≤ LLS.PaperStatements.lowPrimeA y) (hb : 0 ≤ LLS.PaperStatements.lowPrimeB A y)
    (hgap : 0 < LLS.PaperStatements.endpointPointwiseGap A (2096 / 1831) y z) :
    0 < LLS.PaperStatements.endpointPointwiseGap A (2096 / 1831) y (Real.log y) := by
  apply LLS.PaperStatements.pointwise_gap_from_quad le_rfl hy h0 hz ha hb ?_ hgap
  intro t
  have hn : y ≠ 0 := ne_of_gt (zero_lt_one.trans_le hy)
  rw [LLS.PaperStatements.lowPrime_gap_quad hn, LLS.PaperStatements.lowPrime_gap_quad hn]
  ring

private theorem gap_pair_7 :
    0 <
      LLS.PaperStatements.endpointPointwiseGap (2533 / 500) (2096 / 1831) (6633 / 2000)
        (Real.log (6633 / 2000 : ℝ)) := by
  have hlog : (1198909 / 1000000 : ℝ) ≤ Real.log (6633 / 2000 : ℝ) := by
    have hc :
      Analysis.rationalLogIntervalCheck (6633 / 2000) 2 8 (1198909 / 1000000) (1198911 / 1000000) =
        true := by
      decide +kernel
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Analysis.rationalLogIntervalCheck_sound hc).1
  apply gap_at_log (by norm_num only) (by norm_num only) hlog
  · norm_num only [LLS.PaperStatements.lowPrimeA]
  · norm_num only [LLS.PaperStatements.lowPrimeB, LLS.PaperStatements.lowPrimeV]
  · norm_num only [LLS.PaperStatements.endpointPointwiseGap,
      LLS.PaperStatements.fullEndpointEvenExactComparisonGap, Analysis.pointwiseReciprocalLoss]

/-- An odd input with a two-prime divisor of logarithm at most `2533 / 500`
has a prime rejecting witness at most 7 under GRH. Certify the pointwise gap
at a rational radius and round its square down across the finite prime gap. -/
theorem exists_prime_reject_pair_7 {n p q : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hq : q.Prime) (hpq : p * q ∣ n) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hA : Real.log ((p * q : ℕ) : ℝ) ≤ 2533 / 500) : HasRejectingPrime n 7 := by
  exact
    pair_pointwise_cap (bound := 7) (next := 11) hn ho hp hq hpq hg (by norm_num only) hA gap_pair_7
      (by norm_num only) (by decide +kernel)

private theorem gap_pair_13 :
    0 <
      LLS.PaperStatements.endpointPointwiseGap (6293 / 1000) (2096 / 1831) (4123 / 1000)
        (Real.log (4123 / 1000 : ℝ)) := by
  have hlog : (1416581 / 1000000 : ℝ) ≤ Real.log (4123 / 1000 : ℝ) := by
    have hc :
      Analysis.rationalLogIntervalCheck (4123 / 1000) 2 8 (1416581 / 1000000) (1416582 / 1000000) =
        true := by
      decide +kernel
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Analysis.rationalLogIntervalCheck_sound hc).1
  apply gap_at_log (by norm_num only) (by norm_num only) hlog
  · norm_num only [LLS.PaperStatements.lowPrimeA]
  · norm_num only [LLS.PaperStatements.lowPrimeB, LLS.PaperStatements.lowPrimeV]
  · norm_num only [LLS.PaperStatements.endpointPointwiseGap,
      LLS.PaperStatements.fullEndpointEvenExactComparisonGap, Analysis.pointwiseReciprocalLoss]

/-- An odd input with a two-prime divisor of logarithm at most `6293 / 1000`
has a prime rejecting witness at most 13 under GRH. Certify the pointwise gap
at a rational radius and round its square down across the finite prime gap. -/
theorem exists_prime_reject_pair_13 {n p q : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hq : q.Prime) (hpq : p * q ∣ n) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hA : Real.log ((p * q : ℕ) : ℝ) ≤ 6293 / 1000) : HasRejectingPrime n 13 := by
  exact
    pair_pointwise_cap (bound := 13) (next := 17) hn ho hp hq hpq hg (by norm_num only) hA
      gap_pair_13 (by norm_num only) (by decide +kernel)

private theorem gap_pair_19 :
    0 <
      LLS.PaperStatements.endpointPointwiseGap (181 / 25) (2096 / 1831) (47957 / 10000)
        (Real.log (47957 / 10000 : ℝ)) := by
  have hlog : (1567719 / 1000000 : ℝ) ≤ Real.log (47957 / 10000 : ℝ) := by
    have hc :
      Analysis.rationalLogIntervalCheck (47957 / 10000) 2 8 (1567719 / 1000000)
          (1567721 / 1000000) =
        true := by
      decide +kernel
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Analysis.rationalLogIntervalCheck_sound hc).1
  apply gap_at_log (by norm_num only) (by norm_num only) hlog
  · norm_num only [LLS.PaperStatements.lowPrimeA]
  · norm_num only [LLS.PaperStatements.lowPrimeB, LLS.PaperStatements.lowPrimeV]
  · norm_num only [LLS.PaperStatements.endpointPointwiseGap,
      LLS.PaperStatements.fullEndpointEvenExactComparisonGap, Analysis.pointwiseReciprocalLoss]

/-- An odd input with a two-prime divisor of logarithm at most `181 / 25`
has a prime rejecting witness at most 19 under GRH. Certify the pointwise gap
at a rational radius and round its square down across the finite prime gap. -/
theorem exists_prime_reject_pair_19 {n p q : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hq : q.Prime) (hpq : p * q ∣ n) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hA : Real.log ((p * q : ℕ) : ℝ) ≤ 181 / 25) : HasRejectingPrime n 19 := by
  exact
    pair_pointwise_cap (bound := 19) (next := 23) hn ho hp hq hpq hg (by norm_num only) hA
      gap_pair_19 (by norm_num only) (by decide +kernel)

/-- Round the pointwise witness at the larger factor of an ordered semiprime. -/
private theorem semi_pointwise_cap {n p q bound next : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hq : q.Prime) (horder : p < q) (hprod : n = p * q)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {A y : ℝ} (hy : 2 ≤ y)
    (hqA : Real.log q ≤ A)
    (hgap : 0 < LLS.PaperStatements.endpointPointwiseGap A (2096 / 1831) y (Real.log y))
    (hnext : y ^ 2 < (next : ℝ)) (hprimes : ∀ r : Fin next, r.val.Prime → r.val ≤ bound) :
    HasRejectingPrime n bound := by
  have hy₁ : 1 ≤ y := (by norm_num only : (1 : ℝ) ≤ 2).trans hy
  exact
    witness_below_threshold
      (exists_prime_reject_semi_pointwise hn ho hp hq horder hprod hg hy
        (hgap.trans_le
          (LLS.PaperStatements.endpointPointwiseGap_antitone hy₁ (Real.log_nonneg hy₁) hqA)))
      hnext hprimes

/-- Under GRH, if the larger factor of an odd ordered semiprime has logarithm
at most `2533 / 500`, the certified local pointwise gap gives a rejecting prime at most 7. -/
theorem semiprime_pointwise_7 {n p q : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime) (hq : q.Prime)
    (horder : p < q) (hprod : n = p * q)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hqA : Real.log q ≤ 2533 / 500) :
    HasRejectingPrime n 7 := by
  exact
    semi_pointwise_cap (bound := 7) (next := 11) hn ho hp hq horder hprod hg (by norm_num only) hqA
      gap_pair_7 (by norm_num only) (by decide +kernel)

/-- Under GRH, if the larger factor of an odd ordered semiprime has logarithm
at most `6293 / 1000`, the certified local pointwise gap gives a rejecting prime at most 13. -/
theorem semiprime_pointwise_13 {n p q : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime) (hq : q.Prime)
    (horder : p < q) (hprod : n = p * q)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hqA : Real.log q ≤ 6293 / 1000) :
    HasRejectingPrime n 13 := by
  exact
    semi_pointwise_cap (bound := 13) (next := 17) hn ho hp hq horder hprod hg (by norm_num only) hqA
      gap_pair_13 (by norm_num only) (by decide +kernel)

/-- Under GRH, if the larger factor of an odd ordered semiprime has logarithm
at most `181 / 25`, the certified local pointwise gap gives a rejecting prime at most 19. -/
theorem semiprime_pointwise_19 {n p q : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime) (hq : q.Prime)
    (horder : p < q) (hprod : n = p * q)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hqA : Real.log q ≤ 181 / 25) :
    HasRejectingPrime n 19 := by
  exact
    semi_pointwise_cap (bound := 19) (next := 23) hn ho hp hq horder hprod hg (by norm_num only) hqA
      gap_pair_19 (by norm_num only) (by decide +kernel)

/-- For an ordered odd semiprime, a tight profile for the larger factor gives
a rejecting prime at its cutoff under GRH. The prime-gap input rounds the radius square. -/
theorem semiprime_tight_profile {n p q : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime) (hq : q.Prime)
    (horder : p < q) (hprod : n = p * q)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (f : LLS.PaperStatements.LowPrimeProfile) (hlog : Real.log q ≤ f.tightLogCap)
    (hprime : ∀ r : Fin f.nextPrime, r.val.Prime → r.val ≤ f.bound) :
    HasRejectingPrime n f.bound := by
  have hr := LLS.PaperStatements.lowPrimeTight_radius_bounds f
  exact
    semi_pointwise_cap hn ho hp hq horder hprod hg hr.1 hlog
      (LLS.PaperStatements.endpointLowPrimeTight_gap f le_rfl) hr.2 hprime

/-- A proper local passing subgroup with logarithmic level at most `2533 / 500`
gives a prime rejecting witness through 7 at the certified small radius. -/
theorem local_pointwise_7 {n m : ℕ} (hn : 1 < n) (ho : Odd n) (hm : 0 < m) (hd : m ∣ n)
    (hs : ProperPassSubgroup n m) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hlevel : Real.log m ≤ 2533 / 500) : HasRejectingPrime n 7 := by
  apply
    local_pointwise_cap (bound := 7) (next := 11) (y := 6633 / 2000) hn ho hm hd hs hg
      (by norm_num only)
  · apply gap_pair_7.trans_le
    exact
      LLS.PaperStatements.endpointPointwiseGap_antitone (by norm_num only)
        (Real.log_nonneg (by norm_num only)) hlevel
  · norm_num only
  · decide +kernel

/-- A proper local passing subgroup with logarithmic level at most `6293 / 1000`
gives a prime rejecting witness through 13 at the certified small radius. -/
theorem local_pointwise_13 {n m : ℕ} (hn : 1 < n) (ho : Odd n) (hm : 0 < m) (hd : m ∣ n)
    (hs : ProperPassSubgroup n m) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hlevel : Real.log m ≤ 6293 / 1000) : HasRejectingPrime n 13 := by
  apply
    local_pointwise_cap (bound := 13) (next := 17) (y := 4123 / 1000) hn ho hm hd hs hg
      (by norm_num only)
  · apply gap_pair_13.trans_le
    exact
      LLS.PaperStatements.endpointPointwiseGap_antitone (by norm_num only)
        (Real.log_nonneg (by norm_num only)) hlevel
  · norm_num only
  · decide +kernel

/-- For an ordered odd semiprime, the larger factor has a proper Fermat
kernel. A certified radius-eight-or-larger correction and a prime gap
give a rejecting prime at most the selected cutoff under GRH. -/
theorem semiprime_shift_cutoff {n p q bound next : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hq : q.Prime) (horder : p < q) (hprod : n = p * q)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {b d : ℝ} (hb : 8 ≤ b)
    (hd : d < LLS.PaperStatements.fullEndpointEvenGapCorrection b) (hlog : Real.log q ≤ b + d)
    (hnext : b ^ 2 < (next : ℝ)) (hprimes : ∀ r : Fin next, r.val.Prime → r.val ≤ bound) :
    HasRejectingPrime n bound := by
  let : NeZero q := ⟨hq.ne_zero⟩
  let : Fact q.Prime := ⟨hq⟩
  have hdiv : q ∣ n := hprod ▸ dvd_mul_left q p
  have hbad : ¬q - 1 ∣ n - 1 :=
    hprod ▸ NumberTheory.not_sub_one_dvd_prime_mul_sub_one_of_lt hp hq horder
  let H := (powMonoidHom (n - 1) : (ZMod q)ˣ →* (ZMod q)ˣ).ker
  have h :=
    exists_prime_reject_of_local_shift hn ho hdiv H
      (NumberTheory.local_prime_powerKernel_ne_top_of_not_dvd hbad)
      (fun _ ha ↦ PrimeTest.strongMR_local_divisorKernel hn ho hdiv ha) hg hb hd hlog
  rw [add_sub_cancel_right, max_self] at h
  exact witness_below_threshold h hnext hprimes

end PseudoPrime.PrimeTestBounds.MillerRabin
