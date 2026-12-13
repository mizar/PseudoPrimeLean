/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.LLS.PreciseSavingTheorem11S1
import PseudoPrime.LLS.PrimeOutsideImage
public import PseudoPrime.LLS.RationalProfileContracts
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimeFactorParitySplitBounds
public import PseudoPrime.Analysis.ParityRationalWitnessProfiles

/-! # Parity-improved rational Part 1 profile from 3000 -/

@[expose] public section

namespace PseudoPrime.LLS

/-- For q ≥ 3000, parity saves half the small-prime count in the
factor cost. Split at (log q)^(7/10), normalize by log q and absorb
the exceptional prime with the squared-log ratio bound. -/
private theorem parity_factor_cost {q : ℕ} [NeZero q] (hq : 3000 ≤ q) :
    2 * q.primeFactors.card * Real.log (Real.log q) ^ 2 / Real.log q ≤
      (28589 / 7000 : ℝ) * Real.log (Real.log q) + 271 / 250 := by
  let L := Real.log q
  let z := Real.log L
  let u := L ^ (3 / 10 : ℝ)
  have hL8 := Analysis.eight_lt_log_level hq
  have hL : 1 < L := by linarith only [hL8]
  have hL0 : 0 < L := zero_lt_one.trans hL
  have hz0 : 0 < z := Real.log_pos hL
  have hu0 := Real.rpow_pos_of_pos hL0 (3 / 10 : ℝ)
  have hratio := Analysis.log_div_rpow_three_tenths_le hL0
  have hcard :=
    AnalyticNumberTheory.Arithmetic.primeFactors_card_le_half_log_power (NeZero.ne q) hL
      (by norm_num only : (0 : ℝ) < 7 / 10)
  have hpow : L ^ (7 / 10 : ℝ) = L / u := by
    apply (eq_div_iff hu0.ne').mpr
    rw [← Real.rpow_add hL0]
    norm_num only [Real.rpow_one]
  have hcan : L / ((7 / 10 : ℝ) * z) = (10 / 7 : ℝ) * L / z := by
    rw [div_mul_eq_div_div]
    ring
  change (q.primeFactors.card : ℝ) ≤ L ^ (7 / 10 : ℝ) / 2 + 1 + L / ((7 / 10 : ℝ) * z) at hcard
  rw [hpow, hcan] at hcard
  have hm := mul_le_mul_of_nonneg_right hcard (div_nonneg hz0.le hL0.le)
  have he : (L / u / 2 + 1 + (10 / 7 : ℝ) * L / z) * (z / L) = z / u / 2 + z / L + 10 / 7 := by
    calc
      _ = (z / u / 2) * (L / L) + z / L + (10 / 7 : ℝ) * ((L / z) * z / L) := by ring
      _ = z / u / 2 + z / L + 10 / 7 := by
        rw [div_self hL0.ne', div_mul_cancel₀ _ hz0.ne', div_self hL0.ne', mul_one, mul_one]
  rw [he] at hm
  have hstep : (q.primeFactors.card : ℝ) * (z / L) ≤ (1227 / 1000 : ℝ) / 2 + z / L + 10 / 7 := by
    linarith only [hm, hratio]
  have hw := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2 * z by linarith only [hz0])
  have hwe :
    2 * z * ((q.primeFactors.card : ℝ) * (z / L)) = 2 * (q.primeFactors.card : ℝ) * z ^ 2 / L := by
    ring
  rw [hwe] at hw
  rw [show 2 * z * ((1227 / 1000 : ℝ) / 2 + z / L + 10 / 7) = (28589 / 7000 : ℝ) * z + 2 * z ^ 2 / L
      by ring] at hw
  have hsmall := Analysis.twice_log_sq_div_le_of_ge_eight hL8.le
  change 2 * z ^ 2 / L ≤ 271 / 250 at hsmall
  exact hw.trans (add_le_add le_rfl hsmall)

/-- The precise-saving root at q ≥ 3000 meets the uniform parity profile.
Bound the factor cost and discard the nonnegative saving. The smaller
constant 7031/5000 leaves the original parity cutoff valid. -/
theorem preciseSavingRoot_le_parity_shift {q : ℕ} [NeZero q] (hq : 3000 ≤ q) :
    preciseSavingRadiusRoot q ≤
      Real.log q + (42589 / 7000 : ℝ) * Real.log (Real.log q) + 77 / 25 := by
  have hz := Real.log_nonneg (show 1 ≤ Real.log q by linarith only [Analysis.eight_lt_log_level hq])
  have hA : 0 ≤ preciseSavingAuxiliary q := le_max_left _ _
  rw [preciseSavingRadiusRoot, add_assoc, preciseSavingCorrectionTerm]
  apply add_le_add le_rfl
  exact max_le (by linarith only [hz]) (by linarith only [parity_factor_cost hq, hA])

/-- The precise-saving root is positive for q ≥ 3000. Squaring the parity
bound gives a common cutoff for character and subgroup witnesses. -/
theorem preciseSaving_sq_le_parity {q : ℕ} [NeZero q] (hq : 3000 ≤ q) :
    preciseSavingRadiusRoot q ^ 2 ≤
      (Real.log q + (42589 / 7000 : ℝ) * Real.log (Real.log q) + 77 / 25) ^ 2 := by
  have hL := Analysis.eight_lt_log_level hq
  have hpos : 0 ≤ preciseSavingRadiusRoot q :=
    (show 0 ≤ Real.log q by linarith only [hL]).trans (le_add_of_nonneg_right (le_max_left _ _))
  exact pow_le_pow_left₀ hpos (preciseSavingRoot_le_parity_shift hq) 2

/-- Under GRH, a nonprincipal character at q ≥ 3000 has a coprime non-one
prime through (log q+(42589/7000)log log q+77/25)².
Compare the nonnegative precise-saving and parity roots and transfer the pointwise witness.
This is the general-character interface for the sharper profile. -/
theorem exists_prime_neOne_parity3000_GRH {q : ℕ} (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hq : 3000 ≤ q) :
    ∃ p : ℕ,
      p.Prime ∧
        ¬p ∣ q ∧
        χ p ≠ 1 ∧
        (p : ℝ) ≤ (Real.log q + (42589 / 7000 : ℝ) * Real.log (Real.log q) + 77 / 25) ^ 2 := by
  have hq0 : q ≠ 0 := Nat.ne_zero_of_lt ((by decide : (0 : ℕ) < 3000).trans_le hq)
  let : NeZero q := ⟨hq0⟩
  obtain ⟨p, hp, hd, hv, hb⟩ := exists_prime_neOne_preciseSaving_GRH χ hq hne hGRH
  exact ⟨p, hp, hd, hv, hb.trans (preciseSaving_sq_le_parity hq)⟩

/-- Under GRH, q ≥ 3000 and H proper, a coprime outside prime lies through
the parity-improved profile. Use the precise-saving witness and its root bound.
This retains the uniform subgroup and starting-value scope. -/
theorem exists_prime_outside_parity3000_GRH {q : ℕ} (hq : 3000 ≤ q) (H : Subgroup (ZMod q)ˣ)
    (hH : H ≠ ⊤) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ p : ℕ,
      PrimeOutsideSubgroup q H p ∧
        (p : ℝ) ≤ (Real.log q + (42589 / 7000 : ℝ) * Real.log (Real.log q) + 77 / 25) ^ 2 := by
  have hq0 : q ≠ 0 := Nat.ne_zero_of_lt ((by decide : (0 : ℕ) < 3000).trans_le hq)
  let : NeZero q := ⟨hq0⟩
  obtain ⟨p, hp, hd, hb, hout⟩ := exists_prime_outside_preciseSaving_GRH hq H hH hGRH
  exact
    ⟨p, primeOutsideSubgroup_of_image_exclusion H hp hd hout,
      hb.trans (preciseSaving_sq_le_parity hq)⟩

/-- Under GRH, q ≥ 3000 and H proper, the least coprime outside prime lies
through the parity-improved profile. Minimize the unbounded outside-prime predicate.
Minimality holds among all eligible primes, with the same formula and starting value. -/
theorem exists_least_outside_parity3000_GRH {q : ℕ} (hq : 3000 ≤ q) (H : Subgroup (ZMod q)ˣ)
    (hH : H ≠ ⊤) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ p : ℕ,
      PrimeOutsideSubgroup q H p ∧
        (p : ℝ) ≤ (Real.log q + (42589 / 7000 : ℝ) * Real.log (Real.log q) + 77 / 25) ^ 2 ∧
        ∀ r, PrimeOutsideSubgroup q H r → p ≤ r := by
  classical
  obtain ⟨p, hp, hb⟩ := exists_prime_outside_parity3000_GRH hq H hH hGRH
  have hex : ∃ r, PrimeOutsideSubgroup q H r := ⟨p, hp⟩
  exact
    ⟨Nat.find hex, Nat.find_spec hex, (Nat.cast_le.mpr (Nat.find_min' hex hp)).trans hb, fun _ hr ↦
      Nat.find_min' hex hr⟩

/-- The rational tuple (1,42589/7000,77/25) starts at 3000.
The common profile structure stores its positive leading coefficient and own entrance.
This is the current uniform-unit-subgroup candidate. -/
def parityPart1Profile : Analysis.RationalLogarithmicProfile :=
  ⟨1, 42589 / 7000, 77 / 25, by norm_num only, 3000⟩

/-- Under GRH, the parity profile gives a coprime outside prime for every
proper subgroup from 3000. Apply the sharper subgroup theorem and normalize the rational casts.
This attaches a witness proof to the coefficient-and-start pair. -/
theorem parityPart1Profile_bound : UniformSubgroupProfileBound parityPart1Profile := by
  intro q H hH hGRH hq
  obtain ⟨p, hp, hb⟩ := exists_prime_outside_parity3000_GRH hq H hH hGRH
  refine ⟨p, hp, ?_⟩
  simpa only [Analysis.RationalLogarithmicProfile.cutoff, Analysis.logarithmicShiftCutoff,
    Analysis.logarithmicShiftRoot, parityPart1Profile, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one,
    one_mul] using hb

/-- For 3000 ≤ n ≤ m, the parity profile cutoff is nondecreasing.
Apply logarithm monotonicity and the positive-root shifted cutoff comparison.
This preserves the pointwise formula for finite-range envelopes. -/
theorem parityPart1Profile_cutoff_le {n m : ℕ} (hn : 3000 ≤ n) (horder : n ≤ m) :
    parityPart1Profile.cutoff n ≤ parityPart1Profile.cutoff m := by
  have hL := Analysis.eight_lt_log_level hn
  have hL0 : 0 < Real.log n := by linarith only [hL]
  have hz := Real.log_nonneg (show 1 ≤ Real.log n by linarith only [hL])
  have hlog :=
    Real.log_le_log (Nat.cast_pos.mpr ((by decide : (0 : ℕ) < 3000).trans_le hn))
      (Nat.cast_le.mpr horder)
  have hb : -Real.log n ≤ ((42589 / 7000 : ℚ) : ℝ) := by
    norm_num only [Rat.cast_div, Rat.cast_ofNat]
    linarith only [hL]
  have hroot : 0 ≤ Analysis.logarithmicShiftRoot (Real.log n) (42589 / 7000) (77 / 25) := by
    norm_num only [Analysis.logarithmicShiftRoot, Rat.cast_div, Rat.cast_ofNat]
    linarith only [hL, hz]
  exact Analysis.logarithmicShiftCutoff_le_of_le (by norm_num only : (0 : ℚ) < 1) hL0 hlog hb hroot

/-- Under GRH, for 3000 ≤ q ≤ B and H proper, an outside prime lies through
the parity profile at B. Transfer the pointwise witness by monotonicity.
The envelope uses the same coefficient triple and starting value. -/
theorem exists_prime_outside_parityEnvelope_GRH {q B : ℕ} (hq : 3000 ≤ q) (hqB : q ≤ B)
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ p : ℕ, PrimeOutsideSubgroup q H p ∧ (p : ℝ) ≤ parityPart1Profile.cutoff B := by
  obtain ⟨p, hp, hb⟩ := parityPart1Profile_bound q H hH hGRH hq
  exact ⟨p, hp, hb.trans (parityPart1Profile_cutoff_le hq hqB)⟩

/-- The retained uniform-unit-subgroup catalog contains the proved Part 1 profile.
Each retained tuple is eligible and useful below 10^100 among the prepared candidates.
Dominated tuples and larger-start tuples are omitted from this candidate catalog. -/
def retainedRationalProfiles : List Analysis.RationalLogarithmicProfile :=
  [parityPart1Profile]

end PseudoPrime.LLS
