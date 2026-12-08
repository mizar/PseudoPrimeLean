/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds

public import PseudoPrime.PrimeTestBounds.MillerRabin.Target028FiniteRows
public import PseudoPrime.Analysis.ExponentialFixedPointExecution
public import PseudoPrime.PrimeTestBounds.MillerRabin.Target028FiniteGeneralWeight

/-! # Fine rational certificates for finite-cell weights -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational data for one endpoint weight: index and logarithm scale; integer
millionths for the logarithm bounds, coordinate upper bound, and square-root
upper bound; and fixed-point lower bounds for the exponential and weight. -/
structure UniformFineLowerRow where
  cut : ℕ
  b : ℕ
  j : ℕ
  lo : ℤ
  hi : ℤ
  coord : ℕ
  root : ℕ
  exp : ℕ
  weight : ℕ
  deriving DecidableEq

/-- Rational lower coordinate associated with a checked endpoint row. -/
def UniformFineLowerRow.lowerCoord (r : UniformFineLowerRow) : ℚ :=
  567 / 200 + (27 / 25) * (r.lo : ℚ) / 1000000

/-- The executable certificate for a finite-cutoff endpoint. Its checks cover
the logarithm interval, the coordinate and root bounds, the fixed-point
exponential, and the final rational weight comparison. -/
def UniformFineLowerRow.check (r : UniformFineLowerRow) : Bool :=
  Analysis.rationalLogIntervalCheck ((r.cut : ℚ) / (r.b : ℚ)) r.j 32 ((r.lo : ℚ) / 1000000)
      ((r.hi : ℚ) / 1000000) &&
    decide
      (0 < r.b ∧
        r.b ≤ r.cut ∧
        r.coord ≤ 16000000 ∧
        0 ≤ r.lowerCoord ∧
        (567 / 200 : ℚ) + (27 / 25 : ℚ) * (r.hi : ℚ) / 1000000 ≤ (r.coord : ℚ) / 1000000 ∧
        (r.b : ℚ) ≤ ((r.root : ℚ) / 1000000) ^ 2 ∧
        r.exp ≤ Analysis.expFixedPointSignedLowerFast (-(r.coord : ℤ)) 1000000 1000000000 32 ∧
        (r.weight : ℚ) / 100000000 ≤
          r.lowerCoord ^ 5 * ((r.exp : ℚ) / 1000000000) / (120 * ((r.root : ℚ) / 1000000)))

/-- A signed fixed-point exponential at ten-thousandth scale bounds the
actual negative exponential whenever the coordinate is below the endpoint. -/
theorem uniform_fine_exp_lower (u : ℕ) (hu : u ≤ 16000000) {c : ℝ} (hc : c ≤ (u : ℝ) / 1000000) :
    (Analysis.expFixedPointSignedLower (-(u : ℤ)) 1000000 1000000000 32 : ℝ) / 1000000000 ≤
      Real.exp (-c) := by
  have hur : (u : ℝ) ≤ 16000000 := by exact_mod_cast hu
  have hs : (|((-(u : ℤ) : ℤ) : ℝ)| / (1000000 : ℝ)) / (32 + 1 : ℕ) ≤ 1 / 2 := by
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (show (0 : ℝ) ≤ (u : ℝ) from Nat.cast_nonneg u)]
    norm_num only [Nat.cast_add, Nat.cast_ofNat, Nat.reduceAdd]
    linarith only [hur]
  have h :=
    Analysis.exp_fixed_signed_lower_div (-(u : ℤ)) 1000000 1000000000 32 (by decide) (by decide) hs
  simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_ofNat, neg_div] at h
  exact h.trans (Real.exp_le_exp.mpr (by linarith only [hc]))

/-- A successful endpoint check certifies its stated rational lower weight.
The logarithm and fixed-point exponential checkers provide analytic bounds;
the remaining comparisons are rational and transfer through the casts. -/
theorem UniformFineLowerRow.sound (r : UniformFineLowerRow) (hc : r.check = true) :
    (r.weight : ℝ) / 100000000 ≤ refinedScaledWeight r.cut r.b := by
  simp only [UniformFineLowerRow.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hb, hb', hu, hL0, hU, hroot, hexp, hw⟩ := hc.2
  have hb0 : (0 : ℝ) < r.b := Nat.cast_pos.mpr hb
  have hbR : (r.b : ℝ) ≤ r.cut := by exact_mod_cast hb'
  have hX0 : (0 : ℝ) < r.cut := hb0.trans_le hbR
  have hlog := Analysis.rationalLogIntervalCheck_sound hc.1
  simp only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_intCast] at hlog
  have hcoord := target028_scaled_coord_bounds hb0 hX0 hlog.1 hlog.2
  have hL0R : (0 : ℝ) ≤ (r.lowerCoord : ℝ) := Rat.cast_nonneg.mpr hL0
  have hLR : (r.lowerCoord : ℝ) ≤ refinedCoord ((r.b : ℝ) / r.cut) := by
    simpa only [UniformFineLowerRow.lowerCoord, Rat.cast_add, Rat.cast_mul, Rat.cast_div,
      Rat.cast_ofNat, Rat.cast_intCast, mul_div_assoc] using hcoord.1
  have hUR : refinedCoord ((r.b : ℝ) / r.cut) ≤ (r.coord : ℝ) / 1000000 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hU
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast,
      Rat.cast_natCast] at h
    linarith only [hcoord.2, h]
  have hrootR : Real.sqrt r.b ≤ (r.root : ℝ) / 1000000 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · have h := (Rat.cast_le (K := ℝ)).mpr hroot
      simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_pow] using h
  have he :
    (r.exp : ℝ) ≤
      (Analysis.expFixedPointSignedLower (-(r.coord : ℤ)) 1000000 1000000000 32 : ℝ) := by
    exact Nat.cast_le.mpr (by simpa only [Analysis.expFixedPointSignedLowerFast_eq] using hexp)
  have heR : (r.exp : ℝ) / 1000000000 ≤ Real.exp (-refinedCoord ((r.b : ℝ) / r.cut)) := by
    exact
      (div_le_div_of_nonneg_right he (by norm_num only)).trans
        (uniform_fine_exp_lower r.coord hu hUR)
  have hwR := (Rat.cast_le (K := ℝ)).mpr hw
  simp only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_pow, Rat.cast_mul] at hwR
  exact
    hwR.trans
      (target028_scaled_weight_lower hb0 hbR hL0R hLR
        (div_nonneg (Nat.cast_nonneg r.exp) (by norm_num only)) heR hrootR)

/-- Select the lower certificate at an index, using a zero-weight default. -/
def uniformLowerLookup (X : ℕ) (rows : List UniformFineLowerRow) (n : ℕ) : UniformFineLowerRow :=
  (rows.find? (fun r ↦ r.b == n)).getD ⟨X, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The rational lower weight from the selected certificate. -/
def uniformLowerWeight (X : ℕ) (rows : List UniformFineLowerRow) (n : ℕ) : ℚ :=
  ((uniformLowerLookup X rows n).weight : ℚ) / 100000000

/-- A checked table provides the finite principal lower sum on a selected
set of prime powers. The existing Euler atoms supply lower logarithms. -/
theorem uniform_principal_lower_of_rows {X : ℕ} {S : ℚ} (hX : 1 ≤ X) (t : Finset ℕ)
    (ht : t ⊆ refinedEulerPrefixSet) (hcut : t ⊆ Finset.Ioc 0 X) (rows : List UniformFineLowerRow)
    (hcheck : rows.all UniformFineLowerRow.check = true)
    (hrow :
      ∀ n ∈ t,
        uniformLowerLookup X rows n ∈ rows ∧
          (uniformLowerLookup X rows n).b = n ∧ (uniformLowerLookup X rows n).cut = X)
    (hsum : S ≤ ∑ n ∈ t, refinedPsiLower n (refinedEulerData n) * uniformLowerWeight X rows n) :
    (S : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 X, (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X n).re := by
  have hpos : (0 : ℝ) < X := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hX)
  have hw :=
    target028_principal_rows_lower (X := (X : ℝ)) hpos t (uniformLowerWeight X rows) ht
      (by simpa only [Nat.floor_natCast] using hcut)
      (fun n _ ↦
        div_nonneg (Nat.cast_nonneg (uniformLowerLookup X rows n).weight) (by norm_num only))
      (fun n hn ↦ by
        obtain ⟨hm, hi, hx⟩ := hrow n hn
        have hc := (uniformLowerLookup X rows n).sound (List.all_eq_true.mp hcheck _ hm)
        rw [hx, hi] at hc
        simpa only [uniformLowerWeight, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hc)
  simpa only [Nat.floor_natCast] using ((Rat.cast_le (K := ℝ)).mpr hsum).trans hw

end PseudoPrime.PrimeTestBounds.MillerRabin
