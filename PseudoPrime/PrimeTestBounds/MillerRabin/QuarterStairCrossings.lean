/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairGammaCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairWeightCert
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairWeightCert
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairWeightBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairDrops
import all PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.ExtendedSieve
import all PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.Scan

/-! # Prime crossings for the quarter staircase -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private noncomputable def quarterPrefix (a : ℕ) : ℝ :=
  ∑ m ∈ Finset.range 1202610 with m.minFac < a, quarterStairWeight m

private def quarterRootUpper (p : ℕ) : ℕ :=
  quarterCheckedRoot (p * quarterLogScale.toNat ^ 2) + 1

private def quarterMarginTick (p : ℕ) : ℤ :=
  4 * (quarterRootUpper p : ℤ) + 643585473303900

/-- For each prime flag, check the comparison with the prefix before adding
the new prime's lower weight. Return the final prefix ticks on success. -/
private def quarterCrossScan (flag : ℕ → Bool) : ℕ → ℕ → ℤ → Option ℤ
  | 0, _, s => some s
  | k + 1, p, s =>
    if flag p then
      if quarterMarginTick p < 4 * s then
        quarterCrossScan flag k (p + 1) (s + (quarterWeightTicks p p).lower)
      else none
    else quarterCrossScan flag k (p + 1) s

private theorem quarter_prefix_succ {p : ℕ} (hp : 1100 ≤ p) (hu : p + 1 ≤ 1202610) :
    quarterPrefix (p + 1) = quarterPrefix p + (if p.Prime then quarterStairWeight p else 0) := by
  unfold quarterPrefix
  rw [quarter_prefix_advance hp (Nat.le_succ _) hu, Finset.sum_Ico_succ_top (Nat.le_refl p),
    Finset.Ico_self, Finset.sum_empty, zero_add]

private theorem quarter_prime_weight_lower {p : ℕ} (hp : p.Prime) :
    ((quarterWeightTicks p p).lower : ℝ) / quarterLogScale ≤ quarterStairWeight p := by
  rw [quarterStairWeight, ArithmeticFunction.vonMangoldt_apply_prime hp]
  exact (quarter_weight_ticks_log hp.ne_zero hp.ne_zero).1

private theorem quarter_root_upper (p : ℕ) :
    Real.sqrt p ≤ (quarterRootUpper p : ℝ) / quarterLogScale := by
  have hg : (0 : ℝ) < quarterLogScale := Int.cast_pos.mpr quarter_log_scale_pos
  have hcast : (quarterLogScale.toNat : ℝ) = (quarterLogScale : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg quarter_log_scale_pos.le)
  have h := (quarter_sqrt_ticks quarterLogScale.toNat p).2
  rw [hcast, mul_comm] at h
  apply (le_div_iff₀ hg).mpr
  simpa only [quarterRootUpper, quarter_checked_root_eq] using h

private theorem quarter_margin_sound {p : ℕ} {s : ℤ} (h : quarterMarginTick p < 4 * s)
    (hs : (s : ℝ) / quarterLogScale ≤ quarterPrefix p) :
    4 * Real.sqrt p + 643.5854733039 < 4 * quarterPrefix p := by
  have hg : (0 : ℝ) < quarterLogScale := Int.cast_pos.mpr quarter_log_scale_pos
  have ht :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr h : (quarterMarginTick p : ℝ) < ((4 * s : ℤ) : ℝ)) hg
  have hscale : (quarterLogScale : ℝ) = 1000000000000 := by
    norm_num only [quarterLogScale, AnalyticNumberTheory.Cert.Chebyshev.Joint.scale,
      Int.cast_natCast, Nat.cast_ofNat]
  have hnum : (643585473303900 : ℝ) / quarterLogScale = 643.5854733039 := by
    rw [hscale]
    norm_num only
  simp only [quarterMarginTick, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
    add_div, mul_div_assoc, hnum] at ht
  linarith only [quarter_root_upper p, hs, ht]

private theorem quarter_scan_sound {flag : ℕ → Bool} {a k : ℕ} {s t : ℤ} (ha : 1100 ≤ a)
    (hu : a + k ≤ 1202610) (hf : ∀ p, a ≤ p → p < a + k → (flag p = true ↔ p.Prime))
    (hs : (s : ℝ) / quarterLogScale ≤ quarterPrefix a) (hc : quarterCrossScan flag k a s = some t) :
    (t : ℝ) / quarterLogScale ≤ quarterPrefix (a + k) ∧
      ∀ p,
        a ≤ p → p < a + k → p.Prime → 4 * Real.sqrt p + 643.5854733039 < 4 * quarterPrefix p := by
  induction k generalizing a s with
  | zero =>
    have he : s = t := Option.some.inj hc
    refine ⟨by simpa only [Nat.add_zero, he] using hs, ?_⟩
    exact fun _ hl hh _ ↦ False.elim ((not_lt_of_ge hl) hh)
  | succ k ih =>
    have he : a + (k + 1) = (a + 1) + k := by rw [Nat.add_assoc, Nat.add_comm 1 k]
    have ha' : 1100 ≤ a + 1 := ha.trans (Nat.le_succ _)
    have hab : a < a + (k + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have hsuc := quarter_prefix_succ ha ((Nat.succ_le_of_lt hab).trans hu)
    have hf' : ∀ p, a + 1 ≤ p → p < a + 1 + k → (flag p = true ↔ p.Prime) := fun p hl hh ↦
      hf p ((Nat.le_succ a).trans hl) (hh.trans_eq he.symm)
    have hfirst := hf a (Nat.le_refl _) hab
    rw [he]
    by_cases hp : a.Prime
    · have hflag := hfirst.mpr hp
      simp only [quarterCrossScan, hflag, ite_true] at hc
      split at hc
      next
        hm =>
        have hnext :
          ((s + (quarterWeightTicks a a).lower : ℤ) : ℝ) / quarterLogScale ≤
            quarterPrefix (a + 1) := by
          rw [hsuc, ite_eq_left hp, Int.cast_add, add_div]
          exact add_le_add hs (quarter_prime_weight_lower hp)
        have hi := ih ha' (he ▸ hu) hf' hnext hc
        refine ⟨hi.1, fun p hl hh hprime ↦ ?_⟩
        rcases Nat.eq_or_lt_of_le hl with rfl | hlt
        · exact quarter_margin_sound hm hs
        · exact hi.2 p hlt hh hprime
      next _ => cases hc
    · have hflag : ¬flag a = true := fun h ↦ hp (hfirst.mp h)
      simp only [quarterCrossScan, hflag] at hc
      have hnext : (s : ℝ) / quarterLogScale ≤ quarterPrefix (a + 1) := by
        rwa [hsuc, ite_eq_right hp, add_zero]
      have hi := ih ha' (he ▸ hu) hf' hnext hc
      refine ⟨hi.1, fun p hl hh hprime ↦ ?_⟩
      exact hi.2 p (Nat.lt_of_le_of_ne hl (fun h ↦ hp (h ▸ hprime))) hh hprime

private def quarterCrossBlock (a b : ℕ) (s : ℤ) : Option ℤ :=
  let flag := AnalyticNumberTheory.Cert.Chebyshev.Joint.extendedPrimeFlag a b
  quarterCrossScan flag (b - a) a s

private theorem quarter_block_sound {a b : ℕ} {s t : ℤ} (ha : 1100 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1202610) (hc : quarterCrossBlock a b s = some t)
    (hs : (s : ℝ) / quarterLogScale ≤ quarterPrefix a) :
    (t : ℝ) / quarterLogScale ≤ quarterPrefix b ∧
      ∀ p, a ≤ p → p < b → p.Prime → 4 * Real.sqrt p + 643.5854733039 < 4 * quarterPrefix p := by
  have he := Nat.add_sub_of_le hab
  have h :=
    quarter_scan_sound ha (he.symm ▸ hb)
      (fun p hl hh ↦
        AnalyticNumberTheory.Cert.Chebyshev.Joint.extended_prime_flag_iff hl (hh.trans_eq he)
          ((hh.trans_eq he).le.trans (hb.trans (by decide : 1202610 ≤ 1600000))))
      hs hc
  rwa [he] at h

private theorem quarter_cross_1 :
    quarterCrossBlock 109893 110568 492738393716373 = some 493616417668047 := by decide +kernel

private theorem quarter_cross_2 :
    quarterCrossBlock 110568 111243 493616417668047 = some 494662615050006 := by decide +kernel

private theorem quarter_cross_3 :
    quarterCrossBlock 111243 111918 494662615050006 = some 495666174366530 := by decide +kernel

private theorem quarter_cross_4 :
    quarterCrossBlock 111918 112593 495666174366530 = some 496662590936863 := by decide +kernel

private theorem quarter_cross_5 :
    quarterCrossBlock 112593 113268 496662590936863 = some 497719441937327 := by decide +kernel

private theorem quarter_cross_6 :
    quarterCrossBlock 113268 113943 497719441937327 = some 498565811862162 := by decide +kernel

private theorem quarter_cross_7 :
    quarterCrossBlock 113943 114618 498565811862162 = some 499507055470173 := by decide +kernel

private theorem quarter_cross_8 :
    quarterCrossBlock 114618 115289 499507055470173 = some 500441494278694 := by decide +kernel

private theorem quarter_cross_join {a b c : ℕ}
    (h₀ : ∀ p, a ≤ p → p < b → p.Prime → 4 * Real.sqrt p + 643.5854733039 < 4 * quarterPrefix p)
    (h₁ : ∀ p, b ≤ p → p < c → p.Prime → 4 * Real.sqrt p + 643.5854733039 < 4 * quarterPrefix p) :
    ∀ p, a ≤ p → p < c → p.Prime → 4 * Real.sqrt p + 643.5854733039 < 4 * quarterPrefix p := by
  intro p ha hc hp
  rcases lt_or_ge p b with hb | hb
  · exact h₀ p ha hb hp
  · exact h₁ p hb hc hp

private theorem quarter_cross_checked
    (hinit : ((492738393716373 : ℤ) : ℝ) / quarterLogScale ≤ quarterPrefix 109893) :
    ((500441494278694 : ℤ) : ℝ) / quarterLogScale ≤ quarterPrefix 115289 ∧
      ∀ p : ℕ,
        109893 ≤ p →
          p < 115289 → p.Prime → 4 * Real.sqrt p + 643.5854733039 < 4 * quarterPrefix p := by
  have h₁ := quarter_block_sound (by decide) (by decide) (by decide) quarter_cross_1 hinit
  have h₂ := quarter_block_sound (by decide) (by decide) (by decide) quarter_cross_2 h₁.1
  have h₃ := quarter_block_sound (by decide) (by decide) (by decide) quarter_cross_3 h₂.1
  have h₄ := quarter_block_sound (by decide) (by decide) (by decide) quarter_cross_4 h₃.1
  have h₅ := quarter_block_sound (by decide) (by decide) (by decide) quarter_cross_5 h₄.1
  have h₆ := quarter_block_sound (by decide) (by decide) (by decide) quarter_cross_6 h₅.1
  have h₇ := quarter_block_sound (by decide) (by decide) (by decide) quarter_cross_7 h₆.1
  have h₈ := quarter_block_sound (by decide) (by decide) (by decide) quarter_cross_8 h₇.1
  exact
    ⟨h₈.1,
      quarter_cross_join
        (quarter_cross_join (quarter_cross_join h₁.2 h₂.2) (quarter_cross_join h₃.2 h₄.2))
        (quarter_cross_join (quarter_cross_join h₅.2 h₆.2) (quarter_cross_join h₇.2 h₈.2))⟩

private theorem quarter_cross_left {p : ℕ} (h : (663 / 2 : ℝ) ^ 2 < p) : 109893 ≤ p := by
  by_contra! hl
  have hp : (p : ℝ) ≤ 109892 := by exact_mod_cast Nat.le_of_lt_succ hl
  exact h.not_ge (hp.trans (by norm_num only))

private theorem quarter_cross_right {p : ℕ} (h : (p : ℝ) ≤ (339.541 : ℝ) ^ 2) : p < 115289 := by
  by_contra! hr
  have hp : (115289 : ℝ) ≤ p := by exact_mod_cast hr
  exact (by norm_num only : (339.541 : ℝ) ^ 2 < 115289).not_ge (hp.trans h)

private theorem quarter_end_prefix :
    (∑ m ∈ Finset.range 1202610 with (m.minFac : ℝ) ≤ (339.541 : ℝ) ^ 2, quarterStairWeight m) =
      quarterPrefix 115289 := by
  unfold quarterPrefix
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext m
  simp only [Finset.mem_filter]
  refine and_congr_right (fun _ ↦ ⟨quarter_cross_right, fun h ↦ ?_⟩)
  have hm : (m.minFac : ℝ) ≤ 115288 := by exact_mod_cast Nat.le_of_lt_succ h
  exact hm.trans (by norm_num only)

/-- The initial prefix supplies the certified total through base 115288.
Reuse the final crossing block for the fixed-cutoff extension. -/
public theorem quarter_stair_final_prefix
    (hinit :
      492.738393716373 ≤ ∑ m ∈ Finset.range 1202610 with m.minFac < 109893, quarterStairWeight m) :
    500.441494278694 ≤ ∑ m ∈ Finset.range 1202610 with m.minFac < 115289, quarterStairWeight m := by
  have hscale : (quarterLogScale : ℝ) = 1000000000000 := by
    norm_num only [quarterLogScale, AnalyticNumberTheory.Cert.Chebyshev.Joint.scale,
      Int.cast_natCast, Nat.cast_ofNat]
  have hi : ((492738393716373 : ℤ) : ℝ) / quarterLogScale = 492.738393716373 := by
    rw [hscale, Int.cast_ofNat]
    norm_num only
  have he := (quarter_cross_checked (hi.symm ▸ hinit)).1
  rw [hscale, Int.cast_ofNat] at he
  change 500.441494278694 ≤ quarterPrefix 115289
  linarith only [he]

/-- The initial prime-power prefix implies all real margin comparisons
at the in-range prime crossings and at the right endpoint of the quarter extension. -/
public theorem quarter_stair_crossings
    (hinit :
      492.738393716373 ≤ ∑ m ∈ Finset.range 1202610 with m.minFac < 109893, quarterStairWeight m) :
    (∀ p : ℕ,
        p.Prime →
          (663 / 2 : ℝ) ^ 2 < (p : ℝ) →
          (p : ℝ) ≤ (339.541 : ℝ) ^ 2 →
          4 * Real.sqrt p + 643.5854733039 <
            4 * (∑ m ∈ Finset.range 1202610 with m.minFac < p, quarterStairWeight m)) ∧
      (4 * 339.541 + 643.5854733039 <
        4 *
          (∑ m ∈ Finset.range 1202610 with (m.minFac : ℝ) ≤ (339.541 : ℝ) ^ 2,
            quarterStairWeight m)) := by
  have hscale : (quarterLogScale : ℝ) = 1000000000000 := by
    norm_num only [quarterLogScale, AnalyticNumberTheory.Cert.Chebyshev.Joint.scale,
      Int.cast_natCast, Nat.cast_ofNat]
  have hi : ((492738393716373 : ℤ) : ℝ) / quarterLogScale = 492.738393716373 := by
    rw [hscale, Int.cast_ofNat]
    norm_num only
  have h := quarter_cross_checked (hi.symm ▸ hinit)
  refine ⟨fun p hp hl hu ↦ ?_, ?_⟩
  · change _ < 4 * quarterPrefix p
    exact h.2 p (quarter_cross_left hl) (quarter_cross_right hu) hp
  · rw [quarter_end_prefix]
    have he := h.1
    rw [hscale, Int.cast_ofNat] at he
    linarith only [he]

/-- The fixed staircase proves the strict quarter-square witness bound for
UKT inputs between logarithms 663 and 679.082 from a total mass and initial prefix bound. -/
public theorem quarter_stair_ukt_witness_of_mass {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hlower : 663 ≤ Real.log n) (hL : Real.log n ≤ 679.082)
    (hmass : (∑ m ∈ Finset.range 1202610, quarterStairWeight m) ≤ 655.7222738976)
    (hinit :
      492.738393716373 ≤ ∑ m ∈ Finset.range 1202610 with m.minFac < 109893, quarterStairWeight m) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < (1 / 4 : ℝ) * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have h := quarter_stair_crossings hinit
  exact
    quarter_stair_ukt_witness hn ho hu hGRH hlower hL (quarter_stair_budget_of_mass hmass) h.1 h.2

/-- Convert the two certified bands into the total mass upper bound and the
initial prime-power prefix lower bound for the staircase witness proofs. -/
public theorem quarter_stair_bounds_of_bands {l u v : ℤ} (hl : 492537470908892 ≤ l)
    (hupper : u + v ≤ 655722273897600) (hsmall : QuarterMassBand 0 109893 l u)
    (hrest : QuarterMassBand 109893 1202610 0 v) :
    (∑ m ∈ Finset.range 1202610, quarterStairWeight m) ≤ 655.7222738976 ∧
      492.738393716373 ≤
        ∑ m ∈ Finset.range 1202610 with m.minFac < 109893, quarterStairWeight m := by
  have hinit := hsmall.lower_le
  have hmass := (quarter_mass_band_join (by decide) (by decide) hsmall hrest).le_upper
  have hscale : (quarterLogScale : ℝ) = 1000000000000 := by
    norm_num only [quarterLogScale, AnalyticNumberTheory.Cert.Chebyshev.Joint.scale,
      Int.cast_natCast, Nat.cast_ofNat]
  rw [hscale, ← Finset.range_eq_Ico] at hinit hmass
  have h' : (492537470908892 : ℝ) ≤ l := by exact_mod_cast hl
  have h'' : ((u + v : ℤ) : ℝ) ≤ 655722273897600 := by exact_mod_cast hupper
  exact ⟨by linarith only [hmass, h''], quarter_initial_from_small (by linarith only [hinit, h'])⟩

/-- Mass bands before and after the first crossing suffice for the strict
UKT quarter-square witness bound. The sparse higher powers supply the rest of
the initial prefix. -/
public theorem quarter_stair_ukt_witness_of_bands {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hlower : 663 ≤ Real.log n) (hL : Real.log n ≤ 679.082) {l u v : ℤ} (hl : 492537470908892 ≤ l)
    (hupper : u + v ≤ 655722273897600) (hsmall : QuarterMassBand 0 109893 l u)
    (hrest : QuarterMassBand 109893 1202610 0 v) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < (1 / 4 : ℝ) * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  obtain ⟨hmass, hinit⟩ := quarter_stair_bounds_of_bands hl hupper hsmall hrest
  exact quarter_stair_ukt_witness_of_mass hn ho hu hGRH hlower hL hmass hinit

end PseudoPrime.PrimeTestBounds.MillerRabin
