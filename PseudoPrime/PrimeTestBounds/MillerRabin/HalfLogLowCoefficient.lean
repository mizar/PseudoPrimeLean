/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.PairSmallWitness
public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientBoundOn
public import PseudoPrime.LLS.PaperStatements.EndpointLowPrime
import PseudoPrime.LLS.PaperStatements.EndpointLowPrimeTight

/-! # Low coefficient cells at a half-logarithm local modulus -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The tight logarithmic profile supplies a rounded prime witness for any
proper passing subgroup below the profile's certified cap. -/
private theorem local_tight_profile {n m : ℕ} (hn : 1 < n) (ho : Odd n) (hm : 0 < m) (hd : m ∣ n)
    (hs : ProperPassSubgroup n m) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (f : LLS.PaperStatements.LowPrimeProfile) (hlog : Real.log m ≤ f.tightLogCap)
    (hprime : ∀ r : Fin f.nextPrime, r.val.Prime → r.val ≤ f.bound) :
    HasRejectingPrime n f.bound := by
  have hr := LLS.PaperStatements.lowPrimeTight_radius_bounds f
  exact
    local_pointwise_cap hn ho hm hd hs hg hr.1
      (LLS.PaperStatements.endpointLowPrimeTight_gap f hlog) hr.2 hprime

/-- Use a fixed prime cutoff for the entire cell once the local level
is at most half the input logarithm. Three is an immediate witness when
the factor pattern supplies its divisibility instead of a local subgroup. -/
private theorem half_log_cell {T : ℕ → Prop} {a b : ℚ} {A B : ℝ}
    (shape : ∀ {n}, 1 < n → Odd n → T n → 3 ∣ n ∨ HalfLogPassData n) (ha : 0 ≤ a)
    (hb : (b : ℝ) / 2 ≤ A) (h3 : 3 ≤ B) (hB : B ≤ (4 / 25 : ℝ) * (a : ℝ) ^ 2)
    (localWitness :
      ∀ {n m : ℕ},
        1 < n →
          Odd n →
          0 < m →
          m ∣ n →
          ProperPassSubgroup n m →
          AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis →
          Real.log m ≤ A → HasRejectingPrime n B) :
    BoundOn T (4 / 25) a b := by
  apply
    BoundOn.of_fixed ha (by norm_num only) (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hB)
  intro n hn ho _ ht hg hL
  rcases shape hn ho ht with hthree | ⟨m, hm, hd, hl, hs⟩
  · exact
      ⟨3, Nat.prime_three, h3,
        PrimeTest.strongMillerRabinPass_not_of_prime_dvd hn ho Nat.prime_three hthree⟩
  · exact
      localWitness hn ho hm hd hs hg
        (hl.trans ((div_le_div_of_nonneg_right hL (by norm_num only)).trans hb))

section

variable {T : ℕ → Prop} (shape : ∀ {n}, 1 < n → Odd n → T n → 3 ∣ n ∨ HalfLogPassData n)

include shape

/-- The first half-logarithm cell uses the certified prime cutoff 7. -/
private theorem half_cell_1 : BoundOn T (4 / 25) 8 (5066 / 500) := by
  apply
    half_log_cell (A := (2533 / 500)) (B := 7) shape (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact local_pointwise_7

/-- The second half-logarithm cell uses the certified prime cutoff 13. -/
private theorem half_cell_2 : BoundOn T (4 / 25) (5066 / 500) (6293 / 500) := by
  apply
    half_log_cell (A := (6293 / 1000)) (B := 13) shape (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact local_pointwise_13

/-- The third half-logarithm cell uses the certified prime cutoff 23. -/
private theorem half_cell_3 : BoundOn T (4 / 25) (6293 / 500) (8032 / 500) := by
  apply
    half_log_cell (A := (8032 / 1000)) (B := 23) shape (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  intro n m hn ho hm hd hs hg hlog
  exact
    local_tight_profile hn ho hm hd hs hg .p23
      (by
        simpa only [LLS.PaperStatements.LowPrimeProfile.tightLogCap, Rat.cast_div,
          Rat.cast_ofNat] using hlog)
      (by decide +kernel)

/-- The fourth half-logarithm cell uses the certified prime cutoff 41. -/
private theorem half_cell_4 : BoundOn T (4 / 25) (8032 / 500) (9532 / 500) := by
  apply
    half_log_cell (A := (9532 / 1000)) (B := 41) shape (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  intro n m hn ho hm hd hs hg hlog
  exact
    local_tight_profile hn ho hm hd hs hg .p41
      (by
        simpa only [LLS.PaperStatements.LowPrimeProfile.tightLogCap, Rat.cast_div,
          Rat.cast_ofNat] using hlog)
      (by decide +kernel)

/-- The fifth half-logarithm cell uses the certified prime cutoff 53. -/
private theorem half_cell_5 : BoundOn T (4 / 25) (9532 / 500) 20 := by
  apply
    half_log_cell (A := (10907 / 1000)) (B := 53) shape (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  intro n m hn ho hm hd hs hg hlog
  exact
    local_tight_profile hn ho hm hd hs hg .p53
      (by
        simpa only [LLS.PaperStatements.LowPrimeProfile.tightLogCap, Rat.cast_div,
          Rat.cast_ofNat] using hlog)
      (by decide +kernel)

/-- Any factor pattern with the half-logarithm property satisfies the
coefficient four twenty-fifths over the five closed cells from eight to twenty. -/
theorem bound_half_log_8_to20 : BoundOn T (4 / 25) 8 20 := by
  exact
    ((((half_cell_1 shape).join (half_cell_2 shape) le_rfl).join (half_cell_3 shape) le_rfl).join
          (half_cell_4 shape) le_rfl).join
      (half_cell_5 shape) le_rfl

end

end PseudoPrime.PrimeTestBounds.MillerRabin
