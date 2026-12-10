/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientBoundOn
import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientPrefix245
import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientPrefix274
import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientPrefix346
import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientPrefix466
import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientPrefix70
import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientPrefix99
import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientPrefix138
import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientPrefix197
import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientPrefix283
import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientPrefix3424
import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientPrefix4234
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStair679
import PseudoPrime.PrimeTestBounds.MillerRabin.LocalEvenNumerics
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterSquare425
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound4
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound7
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiDPSound10
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix346
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiShiftedCell449
import PseudoPrime.PrimeTestBounds.MillerRabin.SquareFactorBound28
import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrefix346
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell97
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell141
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell184
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell243
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-! # Miller–Rabin bounds on the coefficient grid from 0.160 to 0.250 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A rational logarithm enclosure gives the local correction at radius 10.049. -/
private theorem correction_10049 :
    (36087 / 10000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (10049 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (10049 / 1000) (360871 / 100000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  exact (by norm_num only : (36087 / 10000 : ℝ) < 360871 / 100000).trans_le h

/-- The certified scale-ten recurrence through prime 97 gives the count at budget 129. -/
private theorem semi97_card_129 :
    (weightedPrimeFamily (semiLabels449 97).toFinset semiWeight449 129).card = 37875 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 129 (semiLabels449 97)
      [46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17,
        11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound97 129 (by decide)).symm.trans (by decide +kernel)

/-- A fixed-cutoff semiprime certificate through 97 covers the extra interval at 0.165. -/
private theorem semi_step_165 : BoundOn SemiFactors 0.165 24.5 24.89 := by
  exact
    BoundOn.semi449_cell (B := 97) (next := 101) (H := 129) (C := 37875) (j := 17) (D := 11.2345)
      (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_ofScientific, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_ofScientific]) (by linarith only [Real.log_two_lt_d9])
      semi97_card_129 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_10049
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- Rationally bound the semiprime correction at radius 13.152. -/
private theorem correction_13152 :
    (40062 / 10000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (13152 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (13152 / 1000) (400621 / 100000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  linarith only [h]

/-- Read the existing certified recurrence through prime 167 at budget 164. -/
private theorem semi167_card_164 :
    (weightedPrimeFamily (semiLabels449 167).toFinset semiWeight449 164).card = 553776 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 164 (semiLabels449 167)
      [52, 51, 51, 51, 51, 50, 50, 49, 49, 48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41,
        40, 39, 38, 38, 37, 35, 34, 32, 30, 29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound167 164 (by decide)).symm.trans (by decide +kernel)

/-- Use cutoff 167 for semiprimes in the additional interval at coefficient 0.18. -/
private theorem semi_step_180 : BoundOn SemiFactors 0.18 30.6 30.68 := by
  exact
    BoundOn.semi449_cell (B := 167) (next := 173) (H := 164) (C := 553776) (j := 21) (D := 13.9175)
      (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_ofScientific, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_ofScientific]) (by linarith only [Real.log_two_lt_d9])
      semi167_card_164 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_13152
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- Rationally bound the semiprime correction at radius 15.842. -/
private theorem correction_15842 :
    (42695 / 10000 : ℝ) < LLS.PaperStatements.fullEndpointEvenGapCorrection (15842 / 1000) := by
  have h :=
    localCorrectionCheck_sound
      (show localCorrectionCheck (15842 / 1000) (426951 / 100000) 4 = true by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  exact (by norm_num only : (8539 / 2000 : ℝ) < 426951 / 100000).trans_le h

/-- Read the existing certified recurrence through prime 241 at budget 194. -/
private theorem semi241_card_194 :
    (weightedPrimeFamily (semiLabels449 241).toFinset semiWeight449 194).card = 5302373 := by
  rw [←
    weightedPrimeCount_reverse_eq_card semiWeight449 194 (semiLabels449 241)
      [55, 55, 55, 55, 55, 55, 54, 53, 53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49,
        48, 47, 47, 47, 47, 46, 45, 45, 44, 43, 43, 43, 42, 41, 40, 39, 38, 38, 37, 35, 34, 32, 30,
        29, 26, 24, 20, 17, 11, 7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact (semi_dp_sound241 194 (by decide)).symm.trans (by decide +kernel)

/-- Use cutoff 241 for semiprimes in the additional interval at coefficient 0.205. -/
private theorem semi_step_205 : BoundOn SemiFactors 0.205 34.6 36.28 := by
  exact
    BoundOn.semi449_cell (B := 241) (next := 251) (H := 194) (C := 5302373) (j := 24) (D := 16.1767)
      (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_ofScientific, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_ofScientific]) (by linarith only [Real.log_two_lt_d9])
      semi241_card_194 (by decide +kernel) (by decide +kernel) (by norm_num only) correction_15842
      (by norm_num only [Nat.cast_ofNat]) (by decide +kernel)

/-- Up through log 44, use the existing coefficient 0.16 for the four-factor
and nonuniform triple classes and take the other three bounds as inputs. -/
private theorem low_step_all_types {c a b : ℚ} (hc : 4 / 25 ≤ c) (ha : 8 ≤ a) (hb : b ≤ 44)
    (hs : BoundOn SemiFactors c a b) (hq : BoundOn SquareFactor c a b)
    (hu : BoundOn UniformKorseltTriple c a b) : BoundOn (fun _ ↦ True) c a b :=
  BoundOn.all_types hs hq ((four_bound_eight_to_44.weaken hc).restrict ha hb)
    ((three_bound_eight_to_44.weaken hc).restrict ha hb) hu

/-- Under GRH coefficient 0.165 bounds every odd composite through log 24.89. -/
public theorem bound_eight_to_2489 : BoundOn (fun _ ↦ True) 0.165 8 24.89 := by
  refine (bound_eight_to_245.weaken (by norm_num only)).join (d := 24.5) ?_ (by norm_num only)
  refine
    low_step_all_types (by norm_num only) (by norm_num only) (by norm_num only) semi_step_165 ?_ ?_
  · refine
      BoundOn.of_fixed (B := 89) (by norm_num only) (by norm_num only)
        (by norm_num only [Rat.cast_ofScientific]) ?_
    intro n hn ho _ hs _ hL
    obtain ⟨p, hp, hd⟩ := hs
    exact square_witness_89_to_28 hn ho hp hd (hL.trans (by norm_num only [Rat.cast_ofScientific]))
  · exact
      BoundOn.of_fixed (B := 97) (by norm_num only) (by norm_num only)
        (by norm_num only [Rat.cast_ofScientific]) fun _ hn ho _ hu hg hL ↦
        uniform_witness_97 hn ho hu hg
          (hL.trans (by norm_num only [Rat.cast_ofScientific, Rat.cast_div, Rat.cast_ofNat]))

/-- Under GRH coefficient 0.18 bounds every odd composite through log 30.68. -/
public theorem bound_018_to_3068 : BoundOn (fun _ ↦ True) 0.18 8 30.68 := by
  refine (bound_eight_to_306.weaken (by norm_num only)).join (d := 30.6) ?_ (by norm_num only)
  refine
    low_step_all_types (by norm_num only) (by norm_num only) (by norm_num only) semi_step_180
      ((square_bound_eight_to_35.weaken (by norm_num only)).restrict (by norm_num only)
        (by norm_num only))
      ?_
  exact
    BoundOn.uniform_of_cutoff (X := 141) (B := 139) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_ofScientific, Nat.cast_ofNat]) (by decide +kernel)
      (fun hn ho hu hg hL ↦
        uniform_witness_141 hn ho hu hg
          (hL.trans (by norm_num only [Rat.cast_ofScientific, Rat.cast_div, Rat.cast_ofNat])))

/-- Under GRH coefficient 0.185 also bounds every odd composite through log 30.68. -/
public theorem bound_eight_to_3068 : BoundOn (fun _ ↦ True) 0.185 8 30.68 :=
  bound_018_to_3068.weaken (by norm_num only)

/-- Under GRH coefficient 0.205 bounds every odd composite through log 36.28. -/
public theorem bound_eight_to_3628 : BoundOn (fun _ ↦ True) 0.205 8 36.28 := by
  refine (bound_eight_to_346.weaken (by norm_num only)).join (d := 34.6) ?_ (by norm_num only)
  refine
    low_step_all_types (by norm_num only) (by norm_num only) (by norm_num only) semi_step_205 ?_ ?_
  · refine
      BoundOn.of_fixed (B := 89) (by norm_num only) (by norm_num only)
        (by norm_num only [Rat.cast_ofScientific]) ?_
    intro n hn ho _ hs _ hL
    obtain ⟨p, hp, hd⟩ := hs
    exact
      square_witness_89_to_425 hn ho hp hd
        (hL.trans (by norm_num only [Rat.cast_ofScientific, Rat.cast_div, Rat.cast_ofNat]))
  · exact
      BoundOn.uniform_of_cutoff (X := 243) (B := 241) (by norm_num only) (by norm_num only)
        (by norm_num only [Rat.cast_ofScientific, Nat.cast_ofNat]) (by decide +kernel)
        (fun hn ho hu hg hL ↦
          uniform_witness_243 hn ho hu hg
            (hL.trans (by norm_num only [Rat.cast_ofScientific, Rat.cast_div, Rat.cast_ofNat])))

/-- Tighten a coefficient on a closed logarithmic interval when its witness bound
lies below the next prime throughout the interval. The smaller coefficient needs to
cover only the preceding prime, which it already does at the left endpoint. -/
private theorem tighten_prime_cutoff {c d a b : ℚ} {B next : ℕ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hc : 0 ≤ c) (hB : (B : ℝ) ≤ (c : ℝ) * (a : ℝ) ^ 2) (hnext : (d : ℝ) * (b : ℝ) ^ 2 < (next : ℝ))
    (hprimes : ∀ p : Fin next, p.val.Prime → p.val ≤ B) (h : BoundOn (fun _ ↦ True) d a b) :
    BoundOn (fun _ ↦ True) c a b := by
  intro n hn ho hnprime ht hg hlo hhi
  obtain ⟨p, hp, hp', hf⟩ := h n hn ho hnprime ht hg hlo hhi
  have hlog : 0 ≤ Real.log n := (Rat.cast_nonneg.mpr ha).trans hlo
  have hpn : p < next :=
    Nat.cast_lt.mp
      (hp'.trans_lt
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog hhi 2) (Rat.cast_nonneg.mpr hd)).trans_lt
          hnext))
  have hpB : (p : ℝ) ≤ B := Nat.cast_le.mpr (hprimes ⟨p, hpn⟩ hp)
  exact
    ⟨p, hp,
      (hpB.trans hB).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Rat.cast_nonneg.mpr ha) hlo 2)
          (Rat.cast_nonneg.mpr hc)),
      hf⟩

/-- Under GRH, coefficient 0.175 bounds every odd composite through log 27.588.
The tail comes from the 0.18 proof and the absence of primes between 131 and 137. -/
public theorem bound_eight_to_27588 : BoundOn (fun _ ↦ True) 0.175 8 27.588 := by
  refine (bound_eight_to_274.weaken (by norm_num only)).join ?_ le_rfl
  exact
    tighten_prime_cutoff (B := 131) (next := 137) (by norm_num only) (by norm_num only)
      (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific, Nat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific, Nat.cast_ofNat])
      (by decide +kernel) (bound_eight_to_306.restrict (by norm_num only) (by norm_num only))

/-- Under GRH, coefficient 0.195 bounds every odd composite through log 34.6.
The UKT cutoff is at most 181, and the semiprime cells reach the same endpoint. -/
public theorem bound_0195_to_346 : BoundOn (fun _ ↦ True) (39 / 200) 8 (173 / 5) := by
  refine (bound_eight_to_306.weaken (by norm_num only)).join (d := 153 / 5) ?_ le_rfl
  refine
    low_step_all_types (by norm_num only) (by norm_num only) (by norm_num only)
      (semi_bound_195_306_to_346.restrict (by norm_num only) (by norm_num only))
      ((square_bound_eight_to_35.weaken (by norm_num only)).restrict (by norm_num only)
        (by norm_num only))
      ?_
  exact
    BoundOn.uniform_of_cutoff (X := 184) (B := 181) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) uniform_witness_184

/-- Under GRH, the stronger 0.195 prefix also bounds every odd composite through log 30.903. -/
public theorem bound_eight_to_30903 : BoundOn (fun _ ↦ True) 0.195 8 30.903 := by
  have h := bound_0195_to_346.restrict le_rfl (show (30.903 : ℚ) ≤ 173 / 5 by norm_num only)
  exact h.weaken (by norm_num only)

/-- A low-range grid entry is coefficient `(32 + i) / 200` in increasing order. -/
@[expose]
public def mrLowStepCoefficient (i : Fin 19) : ℚ :=
  (32 + i.val : ℕ) / 200

/-- The inclusive upper logarithmic endpoints of the low-range grid. -/
@[expose]
public def mrLowStepEndpoint (i : Fin 19) : ℚ :=
  ![24.5, 24.89, 27.4, 27.588, 30.68, 30.68, 30.68, 34.6, 34.6, 36.28, 46.6, 70, 99, 138, 197, 283,
      342.4, 423.4, 679.09025]
    i

/-- Turn the strict quarter-square witness through 679.09025 into a prefix bound. -/
private theorem quarter_prefix_bound : BoundOn (fun _ ↦ True) (1 / 4) 8 679.09025 := by
  intro n hn ho hc _ hg ha hb
  obtain ⟨p, hp, hlt, hf⟩ :=
    quarter_stair_witness_67909025 hn ho hc hg ha (by simpa only [Rat.cast_ofScientific] using hb)
  exact ⟨p, hp, by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hlt.le, hf⟩

/-- Transport a known low-range prefix to the coefficients at a grid index. -/
private theorem low_step_of_eq {i : Fin 19} {c U : ℚ} (h : BoundOn (fun _ ↦ True) c 8 U)
    (hc : mrLowStepCoefficient i = c) (hU : mrLowStepEndpoint i = U) :
    BoundOn (fun _ ↦ True) (mrLowStepCoefficient i) 8 (mrLowStepEndpoint i) := by
  rw [hc, hU]
  exact h

/-- For each grid entry, every odd composite in the closed logarithmic interval
from 8 through its endpoint has a rejecting prime bounded by the given coefficient
under GRH. Join existing prefixes with tighter prime cutoffs on the added intervals. -/
public theorem mr_low_step_bound (i : Fin 19) :
    BoundOn (fun _ ↦ True) (mrLowStepCoefficient i) 8 (mrLowStepEndpoint i) := by
  fin_cases i
  · apply low_step_of_eq bound_eight_to_245 <;> decide +kernel
  · apply low_step_of_eq bound_eight_to_2489 <;> decide +kernel
  · apply low_step_of_eq bound_eight_to_274 <;> decide +kernel
  · apply low_step_of_eq bound_eight_to_27588 <;> decide +kernel
  · apply low_step_of_eq bound_018_to_3068 <;> decide +kernel
  · apply low_step_of_eq bound_eight_to_3068 <;> decide +kernel
  · apply low_step_of_eq (bound_eight_to_3068.weaken (d := 0.190) (by norm_num only)) <;>
      decide +kernel
  · apply low_step_of_eq bound_0195_to_346 <;> decide +kernel
  · apply low_step_of_eq bound_eight_to_346 <;> decide +kernel
  · apply low_step_of_eq bound_eight_to_3628 <;> decide +kernel
  · apply low_step_of_eq bound_eight_to_466 <;> decide +kernel
  · apply low_step_of_eq bound_eight_to_70 <;> decide +kernel
  · apply low_step_of_eq bound_eight_to_99 <;> decide +kernel
  · apply low_step_of_eq bound_eight_to_138 <;> decide +kernel
  · apply low_step_of_eq bound_eight_to_197 <;> decide +kernel
  · apply low_step_of_eq bound_eight_to_283 <;> decide +kernel
  · apply low_step_of_eq bound_eight_to_3424 <;> decide +kernel
  · apply low_step_of_eq bound_eight_to_4234 <;> decide +kernel
  · apply low_step_of_eq quarter_prefix_bound <;> decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
