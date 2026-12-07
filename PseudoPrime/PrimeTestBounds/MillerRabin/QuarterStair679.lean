/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairCrossings
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCriterion
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformTo663
import PseudoPrime.PrimeTestBounds.MillerRabin.RejectingPrimeStrict
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairLowMass
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairMomentChecksLow
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairMomentChecksHigh
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairWeightCert
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairWeightBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairDrops
import all PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.ExtendedSieve
import all PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.Scan

/-! # The strict quarter-square Miller–Rabin witness bound through 679.082 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private def quarterExtraUpperTick (r : ℕ × ℕ) : ℤ := (quarterWeightTicks r.2 r.1).upper

private theorem quarter_extra_weight_upper {r : ℕ × ℕ} (h : r ∈ quarterExtraEntries) :
    quarterStairWeight r.1 ≤ (quarterExtraUpperTick r : ℝ) / quarterLogScale := by
  obtain ⟨m,p⟩ := r
  have h' := List.mem_filter.mp h
  obtain ⟨_, _, hprime, i, _, he⟩ :=
    AnalyticNumberTheory.Cert.Chebyshev.Joint.mem_extended_powers.mp h'.1
  have hm : 109893 ≤ m ∧ m < 1202610 := of_decide_eq_true h'.2
  have hwt : ArithmeticFunction.vonMangoldt m = Real.log p := by
    rw [← he, ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero (i+1)),
      ArithmeticFunction.vonMangoldt_apply_prime hprime]
  rw [quarterStairWeight, hwt]
  have hm₀ := Nat.ne_of_gt ((by decide : 0 < 109893).trans_le hm.1)
  exact (quarter_weight_ticks_log hprime.ne_zero hm₀).2

private theorem quarter_extra_has_power {m : ℕ} (hm : m ∈ Finset.Ico 109893 1202610)
    (hpow : IsPrimePow m) (hc : ¬ m.Prime) : m ∈ (quarterExtraEntries.map Prod.fst).toFinset := by
  have h := Finset.mem_Ico.mp hm
  have hcap := h.2.le.trans (by decide : 1202610 ≤ 1600000)
  obtain ⟨p,k,hp,hk,hk',hprime,he⟩ :=
    AnalyticNumberTheory.Cert.Chebyshev.Joint.extended_composite_power hcap hc hpow
  have he' : p^((k-2)+2) = m := by rwa [Nat.sub_add_cancel hk]
  have hrow : (m,p) ∈ AnalyticNumberTheory.Cert.Chebyshev.Joint.extendedPowerEntries :=
    AnalyticNumberTheory.Cert.Chebyshev.Joint.mem_extended_powers.mpr
      ⟨hcap,hp,hprime,k-2,Nat.sub_lt_sub_right hk hk',he'⟩
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(m,p),
    List.mem_filter.mpr ⟨hrow,decide_eq_true h⟩,rfl⟩)

private theorem quarter_extra_upper_sum (rows : List (ℕ × ℕ))
    (hn : (rows.map Prod.fst).Nodup)
    (hw : ∀ r ∈ rows, quarterStairWeight r.1 ≤ (quarterExtraUpperTick r : ℝ) / quarterLogScale) :
    (∑ m ∈ (rows.map Prod.fst).toFinset, quarterStairWeight m) ≤
      (((rows.map quarterExtraUpperTick).sum : ℤ) : ℝ) / quarterLogScale := by
  induction rows with
  | nil => simp only [List.map_nil, List.sum_nil, List.toFinset_nil, Finset.sum_empty,
      Int.cast_zero, zero_div, le_refl]
  | cons r rows ih =>
    have hn' := List.nodup_cons.mp hn
    have hh := ih hn'.2 (fun q hq ↦ hw q (List.mem_cons_of_mem _ hq))
    have hr := hw r (List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, List.toFinset_cons,
      Finset.sum_insert (fun h ↦ hn'.1 (List.mem_toFinset.mp h))]
    exact add_le_add hr hh

private theorem quarter_extra_upper_check :
    (quarterExtraEntries.map quarterExtraUpperTick).sum = 200922807766 := by
  decide +kernel

private theorem quarter_extra_fold_upper :
    (∑ m ∈ Finset.Ico 109893 1202610, if m.Prime then 0 else quarterStairWeight m) ≤
      ∑ m ∈ (quarterExtraEntries.map Prod.fst).toFinset, quarterStairWeight m := by
  let M := (quarterExtraEntries.map Prod.fst).toFinset
  have hsub : M ⊆ Finset.Ico 109893 1202610 := by
    intro m hm
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact (Finset.mem_filter.mp (quarter_extra_row hr).1).1
  have he : M = (Finset.Ico 109893 1202610).filter (fun m ↦ m ∈ M) := by
    ext m
    simp only [Finset.mem_filter]
    exact ⟨fun hm ↦ ⟨hsub hm,hm⟩,fun hm ↦ hm.2⟩
  change _ ≤ ∑ m ∈ M, quarterStairWeight m
  rw [he, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro m hm
  by_cases hp : m.Prime
  · rw [ite_eq_left hp]
    exact ite_nonneg (quarter_stair_weight_nonneg m) le_rfl
  · rw [ite_eq_right hp]
    by_cases hpow : IsPrimePow m
    · rw [ite_eq_left (quarter_extra_has_power hm hpow hp)]
    · simp only [quarterStairWeight, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow,
        zero_div, mul_zero, zero_mul, ite_self, le_refl]

/-- Only the sparse higher powers contribute to the composite part of the
mass above the first crossing. The sieve enumeration certifies its upper sum. -/
private theorem quarter_extra_mass_upper :
    (∑ m ∈ Finset.Ico 109893 1202610, if m.Prime then 0 else quarterStairWeight m) ≤
      0.200922807766 := by
  have h := quarter_extra_upper_sum quarterExtraEntries quarter_extra_check.1
    (fun _ hr ↦ quarter_extra_weight_upper hr)
  rw [quarter_extra_upper_check] at h
  have ht : ((200922807766 : ℤ) : ℝ) / quarterLogScale = 0.200922807766 := by
    norm_num only [quarterLogScale, AnalyticNumberTheory.Cert.Chebyshev.Joint.scale,
      Int.cast_natCast, Int.cast_ofNat, Nat.cast_ofNat]
  rw [ht] at h
  exact quarter_extra_fold_upper.trans h

private theorem quarter_large_mass : QuarterMassBand 109893 1202610 0 163184802925906 := by
  constructor
  · simp only [Int.cast_zero, zero_div]
    exact Finset.sum_nonneg (fun m _ ↦ quarter_stair_weight_nonneg m)
  · have hpr := quarter_prime_mass_le_ticks
    have he := quarter_moment_ticks_join (by decide) (by decide)
      quarter_moment_ticks_low quarter_moment_ticks_high
    rw [he] at hpr
    have hg : (quarterLogScale : ℝ) = 1000000000000 := by
      norm_num only [quarterLogScale, AnalyticNumberTheory.Cert.Chebyshev.Joint.scale,
        Int.cast_natCast, Nat.cast_ofNat]
    have hm : (∑ m ∈ Finset.Ico 109893 1202610, quarterStairWeight m) =
        (∑ m ∈ Finset.Ico 109893 1202610, if m.Prime then quarterStairWeight m else 0) +
          ∑ m ∈ Finset.Ico 109893 1202610, if m.Prime then 0 else quarterStairWeight m := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hp : m.Prime
      · simp only [ite_eq_left hp, add_zero]
      · simp only [ite_eq_right hp, zero_add]
    rw [hm, hg]
    rw [hg] at hpr
    norm_num only [Int.cast_add, Int.cast_ofNat] at hpr ⊢
    linarith only [hpr, quarter_extra_mass_upper]

/-- Under GRH, an odd UKT input greater than one with log in `[663, 679.082]`
has a rejecting prime at most the quarter-square cutoff. The certified
mass and prefix margins supply a strict witness, which is weakened here
for the interval join. -/
private theorem quarter_stair_ukt_679082 {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hlower : 663 ≤ Real.log n) (hL : Real.log n ≤ 679.082) :
    HasRejectingPrime n ((1 / 4 : ℝ) * Real.log n ^ 2) := by
  obtain ⟨p, hp, hb, hfail⟩ :=
    quarter_stair_ukt_witness_of_bands hn ho hu hGRH hlower hL (by decide) (by decide)
      quarter_low_mass quarter_large_mass
  exact ⟨p, hp, hb.le, hfail⟩

/-- Join the existing UKT intervals to the certified staircase at logarithm
663, yielding a quarter-square witness through 679.082 for UKT composites. -/
public theorem quarter_ukt_witness_to679082 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hnp : ¬n.Prime)
    (hu : UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hln : Real.log n ≤ 679.082) : HasRejectingPrime n (max 2 ((1 / 4 : ℝ) * Real.log n ^ 2)) := by
  by_cases h : Real.log n ≤ 663
  · exact quarter_ukt_witness_to663 hn ho hnp hu hGRH h
  exact (quarter_stair_ukt_679082 hn ho hu hGRH (le_of_not_ge h) hln).mono (le_max_right _ _)

/-- Under GRH, every odd composite greater than one with logarithm at most
679.082 has a rejecting prime base through the quarter-square cutoff or
base two. UKT inputs use the finite interval proof and non-UKT inputs
use their unrestricted bound. -/
public theorem quarter_witness_to679082 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hnp : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hln : Real.log n ≤ 679.082) :
    HasRejectingPrime n (max 2 ((1 / 4 : ℝ) * Real.log n ^ 2)) := by
  by_cases hu : UniformKorseltTriple n
  · exact quarter_ukt_witness_to679082 hn ho hnp hu hGRH hln
  · exact quarter_nonuniform_witness hn ho hnp hu hGRH

/-- On the closed logarithmic interval `[8,679.082]`, the quarter-square
bound yields a strict prime witness. The cutoff is transcendental and
cannot coincide with a prime base. -/
public theorem quarter_stair_witness_679082 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hnp : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (h8 : 8 ≤ Real.log n) (hL : Real.log n ≤ 679.082) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < (1 / 4 : ℝ) * Real.log n ^ 2 ∧
      ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcut : (2 : ℝ) ≤ (1 / 4 : ℝ) * Real.log n ^ 2 := by
    have hsq := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 8) h8 2
    linarith only [hsq]
  have hw := quarter_witness_to679082 hn ho hnp hGRH hL
  have heq : (((1 / 4 : ℚ) : ℝ)) = 1 / 4 := by norm_num only
  rw [max_eq_right hcut, ← heq] at hw
  rw [← heq]
  exact hw.exists_strict_rat hn (by norm_num only)

/-- Under GRH, passing every prime base at most `max 2 ((log n)^2 / 4)`
characterizes primality for odd `n > 1` with `log n ≤ 679.082`. The reverse
direction uses the prime criterion at the larger log-square cutoff. -/
public theorem prime_millerRabin_025_L679082_criterion
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n : ℕ} (hn : 1 < n)
    (hln : Real.log n ≤ 679.082) (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 ((1 / 4 : ℝ) * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime :=
  quarter_criterion_of_witness ho fun hnp ↦ quarter_witness_to679082 hn ho hnp hGRH hln

end PseudoPrime.PrimeTestBounds.MillerRabin
