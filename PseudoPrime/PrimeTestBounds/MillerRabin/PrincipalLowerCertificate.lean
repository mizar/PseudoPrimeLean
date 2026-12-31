/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.PrincipalLog

public import PseudoPrime.PrimeTestBounds.MillerRabin.Target028FiniteRows
public import PseudoPrime.Analysis.ExponentialFixedPointExecution
public import PseudoPrime.PrimeTestBounds.MillerRabin.Target028FiniteGeneralWeight

/-! # Fine rational certificates for finite-cell weights -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A row stores the cutoff, endpoint and log reduction index. The log interval,
upper coordinate and upper square root use denominator `scale`. The exponential
lower bound uses 10⁹ and the weight uses `weightScale`. The checker verifies
these bounds before the row contributes to a principal sum. -/
structure LowerRow (scale weightScale : ℕ) where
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

variable {scale weightScale : ℕ}

/-- Rational lower coordinate associated with a checked endpoint row. -/
def LowerRow.lowerCoord (r : LowerRow scale weightScale) : ℚ :=
  567 / 200 + (27 / 25) * (r.lo : ℚ) / scale

/-- The executable certificate for a finite-cutoff endpoint. Its checks cover
the logarithm interval, the coordinate and root bounds, the fixed-point
exponential, and the final rational weight comparison. -/
def LowerRow.check (r : LowerRow scale weightScale) : Bool :=
  principalLogCheck scale ((r.cut : ℚ) / (r.b : ℚ)) r.j 32 ((r.lo : ℚ) / scale)
      ((r.hi : ℚ) / scale) &&
    decide
      (0 < r.b ∧
        r.b ≤ r.cut ∧
        r.coord ≤ 16 * scale ∧
        0 ≤ r.lowerCoord ∧
        (567 / 200 : ℚ) + (27 / 25 : ℚ) * (r.hi : ℚ) / scale ≤ (r.coord : ℚ) / scale ∧
        (r.b : ℚ) ≤ ((r.root : ℚ) / scale) ^ 2 ∧
        r.exp ≤ Analysis.expFixedPointSignedLowerFast (-(r.coord : ℤ)) scale 1000000000 32 ∧
        (r.weight : ℚ) / weightScale ≤
          r.lowerCoord ^ 5 * ((r.exp : ℚ) / 1000000000) / (120 * ((r.root : ℚ) / scale)))

/-- The size check puts the argument in the Taylor range. Monotonicity then
transfers the lower bound to the true coordinate. -/
theorem scaled_exp_lower (hs : 0 < scale) (u : ℕ) (hu : u ≤ 16 * scale) {c : ℝ}
    (hc : c ≤ (u : ℝ) / scale) :
    (Analysis.expFixedPointSignedLower (-(u : ℤ)) scale 1000000000 32 : ℝ) / 1000000000 ≤
      Real.exp (-c) := by
  have hur : (u : ℝ) / scale ≤ 16 := (div_le_iff₀ (Nat.cast_pos.mpr hs)).mpr (by exact_mod_cast hu)
  have hsize : (|((-(u : ℤ) : ℤ) : ℝ)| / (scale : ℝ)) / (32 + 1 : ℕ) ≤ 1 / 2 := by
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (show (0 : ℝ) ≤ (u : ℝ) from Nat.cast_nonneg u)]
    norm_num only [Nat.cast_add, Nat.cast_ofNat, Nat.reduceAdd]
    linarith only [hur]
  have h := Analysis.exp_fixed_signed_lower_div (-(u : ℤ)) scale 1000000000 32 hs (by decide) hsize
  simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_ofNat, neg_div] at h
  exact h.trans (Real.exp_le_exp.mpr (neg_le_neg hc))

/-- Read the positive endpoint and its cutoff bound from the check. -/
theorem LowerRow.bounds (r : LowerRow scale weightScale) (hc : r.check = true) :
    0 < r.b ∧ r.b ≤ r.cut := by
  simp only [LowerRow.check, principal_log_eq, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨hc.2.1, hc.2.2.1⟩

variable [NeZero scale]

/-- A successful endpoint check certifies its stated rational lower weight.
The logarithm and fixed-point exponential checkers provide analytic bounds;
the remaining comparisons are rational and transfer through the casts. -/
theorem LowerRow.sound (r : LowerRow scale weightScale) (hc : r.check = true) :
    (r.weight : ℝ) / weightScale ≤ refinedScaledWeight r.cut r.b := by
  simp only [LowerRow.check, principal_log_eq, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hb, hb', hu, hL0, hU, hroot, hexp, hw⟩ := hc.2
  have hb0 : (0 : ℝ) < r.b := Nat.cast_pos.mpr hb
  have hbR : (r.b : ℝ) ≤ r.cut := by exact_mod_cast hb'
  have hX0 : (0 : ℝ) < r.cut := hb0.trans_le hbR
  have hlog := Analysis.rationalLogIntervalCheck_sound hc.1
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast] at hlog
  have hcoord := target028_scaled_coord_bounds hb0 hX0 hlog.1 hlog.2
  have hL0R : (0 : ℝ) ≤ (r.lowerCoord : ℝ) := Rat.cast_nonneg.mpr hL0
  have hLR : (r.lowerCoord : ℝ) ≤ refinedCoord ((r.b : ℝ) / r.cut) := by
    simpa only [LowerRow.lowerCoord, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat,
      Rat.cast_intCast, Rat.cast_natCast, mul_div_assoc] using hcoord.1
  have hUR : refinedCoord ((r.b : ℝ) / r.cut) ≤ (r.coord : ℝ) / scale := by
    have h := (Rat.cast_le (K := ℝ)).mpr hU
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast,
      Rat.cast_natCast] at h
    exact hcoord.2.trans (by simpa only [mul_div_assoc] using h)
  have hrootR : Real.sqrt r.b ≤ (r.root : ℝ) / scale := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have h := (Rat.cast_le (K := ℝ)).mpr hroot
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow] using h
  have he :
    (r.exp : ℝ) ≤ (Analysis.expFixedPointSignedLower (-(r.coord : ℤ)) scale 1000000000 32 : ℝ) := by
    exact Nat.cast_le.mpr (by simpa only [Analysis.expFixedPointSignedLowerFast_eq] using hexp)
  have heR : (r.exp : ℝ) / 1000000000 ≤ Real.exp (-refinedCoord ((r.b : ℝ) / r.cut)) := by
    exact
      (div_le_div_of_nonneg_right he (by norm_num only)).trans
        (scaled_exp_lower (NeZero.pos scale) r.coord hu hUR)
  have hwR := (Rat.cast_le (K := ℝ)).mpr hw
  simp only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_pow, Rat.cast_mul] at hwR
  exact
    hwR.trans
      (target028_scaled_weight_lower hb0 hbR hL0R hLR
        (div_nonneg (Nat.cast_nonneg r.exp) (by norm_num only)) heR hrootR)

/-- A checked endpoint bounds the weight at an earlier index. For indices
below 11 the selected endpoint must coincide with the index. -/
theorem LowerRow.weight_le (r : LowerRow scale weightScale) (hc : r.check = true) {n X : ℕ}
    (hn : n ≤ r.b) (hs : 11 ≤ n ∨ n = r.b) (hx : r.cut = X) (hu : X ≤ 2701) :
    (((r.weight : ℚ) / weightScale : ℚ) : ℝ) ≤ refinedScaledWeight X n := by
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, ← hx]
  refine (r.sound hc).trans ?_
  rcases hs with hl | he
  · exact
      target028_weight_antitone_finite (by exact_mod_cast hl) (Nat.cast_le.mpr hn)
        (Nat.cast_le.mpr (r.bounds hc).2) (by exact_mod_cast hx.le.trans hu)
  · exact le_of_eq (congrArg (fun k : ℕ ↦ refinedScaledWeight r.cut k) he.symm)

/-- For a positive cutoff up to 2701, the checked Euler atoms and selected
endpoint rows bound the principal sum. The endpoint check also puts each
index below the cutoff, even when the prefix extends the original table. -/
theorem principal_lower_selected {X : ℕ} (hx : 0 < X) (hu : X ≤ 2701) (s : Finset ℕ)
    (data : ℕ → RefinedEulerAtom) (row : ℕ → LowerRow scale weightScale)
    {rows : List (LowerRow scale weightScale)}
    (hd : ∀ n ∈ s, IsPrimePow n → refinedEulerAtomCheck 24 n (data n) = true)
    (hc : ∀ r ∈ rows, r.check = true)
    (hs :
      ∀ n ∈ s, 1 ≤ n ∧ row n ∈ rows ∧ n ≤ (row n).b ∧ (11 ≤ n ∨ n = (row n).b) ∧ (row n).cut = X) :
    ((∑ n ∈ s, refinedPsiLower n (data n) * ((row n).weight / (weightScale : ℚ)) : ℚ) : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 ⌊(X : ℝ)⌋₊,
        (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X n).re := by
  refine
    target028_principal_checked_rows (Nat.cast_pos.mpr hx) s data
      (fun n ↦ (row n).weight / (weightScale : ℚ)) hd ?_
      (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  · intro n hn
    obtain ⟨hp, hm, hb, _, he⟩ := hs n hn
    rw [Nat.floor_natCast]
    exact Finset.mem_Ioc.mpr ⟨hp, hb.trans (((row n).bounds (hc _ hm)).2.trans he.le)⟩
  · intro n hn
    obtain ⟨_, hm, hb, hsplit, he⟩ := hs n hn
    exact (row n).weight_le (hc _ hm) hb hsplit he hu

end PseudoPrime.PrimeTestBounds.MillerRabin
