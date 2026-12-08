/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.GammaExpRationalBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ReciprocalMangoldtIntervalRH
import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.PrimeTicks
public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFinite027
import all PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFinite027
import PseudoPrime.PrimeTestBounds.MillerRabin.Finite027CoarseErrors
import all PseudoPrime.PrimeTestBounds.MillerRabin.Finite027CoarseMass
import all PseudoPrime.PrimeTestBounds.MillerRabin.Finite027MeanScan
import all PseudoPrime.PrimeTestBounds.MillerRabin.Finite027SignedPrefix
import all PseudoPrime.PrimeTestBounds.MillerRabin.Finite027Staircase
import PseudoPrime.PrimeTestBounds.MillerRabin.Finite027TailFloor
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope

/-! # Unsigned staircase mass and its uniform-triple correction -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private def psiEightTick (m : ℕ) : ℕ :=
  if IsPrimePow m then
    let grid := AnalyticNumberTheory.Cert.Chebyshev.Joint.gridTicks
    (AnalyticNumberTheory.Cert.Chebyshev.Joint.primeTicks grid (grid 32) m.minFac).2
  else 0

private theorem psi_eight_tick_sound (m : ℕ) :
    (AnalyticNumberTheory.Cert.Chebyshev.Joint.scale : ℝ) * ArithmeticFunction.vonMangoldt m ≤
      (psiEightTick m : ℝ) := by
  by_cases hp : IsPrimePow m
  · rw [psiEightTick, ArithmeticFunction.vonMangoldt_apply, ite_eq_left hp, ite_eq_left hp]
    exact
      (AnalyticNumberTheory.Cert.Chebyshev.Joint.primeTicks_sound
          (Nat.ne_of_gt (Nat.minFac_pos m))).2
  · simp only [psiEightTick, ArithmeticFunction.vonMangoldt_apply, ite_eq_right hp, mul_zero,
      Nat.cast_zero, le_rfl]

private def psiEightBlock (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 298, psiEightTick (1 + 298 * j + i)

private def psiEightCap (j : ℕ) : ℕ :=
  (#[299283000000000, 288330000000000, 309770000000000, 288981000000000, 308547000000000,
          299790000000000, 284641000000000, 316124000000000, 268446000000000,
          329681000000000])[j]?.getD
    0

private theorem psi_eight_block_check (j : Fin 10) : psiEightBlock j ≤ psiEightCap j := by
  fin_cases j <;> decide +kernel

private theorem psi_eight_tick_sum :
    (∑ i ∈ Finset.Ioc 0 2980, psiEightTick i) ≤
      2994 * AnalyticNumberTheory.Cert.Chebyshev.Joint.scale := by
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range (f := psiEightTick)]
  change (∑ i ∈ Finset.range (298 * 10), psiEightTick (1 + i)) ≤ _
  rw [mean_groups_sum]
  refine (Finset.sum_le_sum (g := psiEightCap) ?_).trans ?_
  · intro j hj
    exact psi_eight_block_check ⟨j, Finset.mem_range.mp hj⟩
  · decide +kernel

private theorem psi_exp_eight_upper : Chebyshev.psi (Real.exp 8) ≤ 2994 := by
  have hs : (0 : ℝ) < AnalyticNumberTheory.Cert.Chebyshev.Joint.scale := by
    norm_num only [AnalyticNumberTheory.Cert.Chebyshev.Joint.scale, Nat.cast_pow, Nat.cast_ofNat]
  have hbound :
    ((∑ i ∈ Finset.Ioc 0 2980, psiEightTick i : ℕ) : ℝ) ≤
      2994 * AnalyticNumberTheory.Cert.Chebyshev.Joint.scale := by
    exact_mod_cast psi_eight_tick_sum
  apply le_of_mul_le_mul_left _ hs
  rw [Chebyshev.psi_eq_sum_Icc, coarse_floor_exp_eight, ←
    Finset.sum_Ioc_add_eq_sum_Icc (Nat.zero_le 2980), ArithmeticFunction.map_zero, add_zero,
    Finset.mul_sum]
  have h := Finset.sum_le_sum (s := Finset.Ioc 0 2980) (fun m _ ↦ psi_eight_tick_sound m)
  rw [Nat.cast_sum] at hbound
  exact h.trans (hbound.trans_eq (mul_comm _ _))

/-- The exact integer cutoff at exp(8) and a finite upper bound for psi give
a relative left-boundary error at most 0.0047. -/
public theorem finite027_log_eight_error :
    (Chebyshev.psi (Real.exp 8) - Real.exp 8) / Real.exp 8 ≤ 0.0047 := by
  have h := Nat.floor_le (Real.exp_pos (8 : ℝ)).le
  rw [coarse_floor_exp_eight] at h
  have h' : (2980 : ℝ) ≤ Real.exp 8 := by exact_mod_cast h
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  nlinarith only [h', psi_exp_eight_upper]

/-- The endpoint-dependent part of the RH reciprocal Mangoldt error in
logarithmic coordinates. The left boundary term is accounted for separately. -/
private noncomputable def unsignedSpanError (a b : ℝ) : ℝ :=
  ((2 * a ^ 2 + 8 * a + 16) * Real.exp (-a / 2) - (b ^ 2 + 8 * b + 16) * Real.exp (-b / 2)) /
    (8 * Real.pi)

private noncomputable def unsignedBandError (i : ℕ) (a b : ℝ) : ℝ :=
  unsignedSpanError a b + if i = 0 then 0.0047 else a ^ 2 * Real.exp (-a / 2) / (8 * Real.pi)

/-- The certified lower contribution of a logarithmic band with a pointwise
lower weight `p`. For nonnegative `p` use the lower reciprocal sum, and
for negative `p` use the upper sum. Band zero starts at logarithm eight. -/
public noncomputable def finite027UnsignedBand (i : ℕ) (a b p : ℝ) : ℝ :=
  if 0 ≤ p then p * (b - a - unsignedBandError i a b) else p * (b - a + unsignedBandError i a b)

private theorem unsigned_band_bracket (hRH : RiemannHypothesis) {i : ℕ} {a b : ℝ} (ha : 8 ≤ a)
    (hab : a ≤ b) (hfirst : i = 0 → a = 8) :
    let S :=
      ∑ m ∈ Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊, ArithmeticFunction.vonMangoldt m / (m : ℝ)
    b - a - unsignedBandError i a b ≤ S ∧ (i ≠ 0 → S ≤ b - a + unsignedBandError i a b) := by
  have hab' := Real.exp_le_exp.mpr hab
  have ha' : 8 ≤ Real.log (Real.exp a) := by simpa only [Real.log_exp] using ha
  by_cases hi : i = 0
  · have h :=
      AnalyticNumberTheory.Arithmetic.reciprocal_mangoldt_left_centered hRH (Real.exp_pos a) hab'
        ha'
    rw [Real.log_exp, Real.log_exp] at h
    have hh : (Chebyshev.psi (Real.exp a) - Real.exp a) / Real.exp a ≤ 0.0047 := by
      rw [hfirst hi]
      exact finite027_log_eight_error
    refine ⟨?_, fun hneq ↦ (hneq hi).elim⟩
    simp only [unsignedBandError, ite_eq_left hi, unsignedSpanError]
    linarith only [(abs_le.mp h).1, hh]
  · have h :=
      AnalyticNumberTheory.Arithmetic.reciprocal_mangoldt_interval_sharp hRH (Real.exp_pos a) hab'
        ha'
    rw [Real.log_exp, Real.log_exp] at h
    have he :
      ((3 * a ^ 2 + 8 * a + 16) * Real.exp (-a / 2) - (b ^ 2 + 8 * b + 16) * Real.exp (-b / 2)) /
          (8 * Real.pi) =
        unsignedBandError i a b := by
      simp only [unsignedBandError, ite_eq_right hi, unsignedSpanError]
      ring
    rw [he] at h
    exact ⟨by linarith only [(abs_le.mp h).1], fun _ ↦ by linarith only [(abs_le.mp h).2]⟩

private theorem unsigned_band_le (hRH : RiemannHypothesis) {i : ℕ} {a b p : ℝ} (ha : 8 ≤ a)
    (hab : a ≤ b) (hfirst : i = 0 → a = 8 ∧ 0 ≤ p)
    (hp : ∀ y ∈ Set.Icc a b, p ≤ Real.exp (y / 2) * finite027StairCorrelation y) :
    finite027UnsignedBand i a b p ≤
      ∑ m ∈ Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊,
        (Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m)) *
          (ArithmeticFunction.vonMangoldt m / (m : ℝ)) := by
  let S := ∑ m ∈ Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊, ArithmeticFunction.vonMangoldt m / (m : ℝ)
  have hs :
    p * S ≤
      ∑ m ∈ Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊,
        (Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m)) *
          (ArithmeticFunction.vonMangoldt m / (m : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    exact
      mul_le_mul_of_nonneg_right (hp _ (finite027_log_nat_band hm))
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg m))
  have h := unsigned_band_bracket hRH ha hab (fun hi ↦ (hfirst hi).1)
  refine le_trans ?_ hs
  by_cases hpos : 0 ≤ p
  · rw [finite027UnsignedBand, ite_eq_left hpos]
    exact mul_le_mul_of_nonneg_left h.1 hpos
  · rw [finite027UnsignedBand, ite_eq_right hpos]
    exact mul_le_mul_of_nonpos_left (h.2 (fun hi ↦ hpos (hfirst hi).2)) (le_of_not_ge hpos)

private theorem sum_ioc_partition {f : ℕ → ℝ} {k : ℕ → ℕ} (hk : Monotone k) (n : ℕ) :
    ∑ m ∈ Finset.Ioc (k 0) (k n), f m =
      ∑ i ∈ Finset.range n, ∑ m ∈ Finset.Ioc (k i) (k (i + 1)), f m := by
  induction n with
  | zero => simp only [Finset.Ioc_self, Finset.sum_range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [← Finset.sum_Ioc_consecutive _ (hk (Nat.zero_le n)) (hk (Nat.le_succ n)), ih,
      Finset.sum_range_succ]

/-- A partition of [8, 28.25] whose certified band contributions sum to
49.58 supplies the desired unsigned mass 72.22. The first band uses the
finite Chebyshev bound at exp(8), and the prefix contributes 22.64. -/
public theorem finite027_unsigned_mass_of_bands (hRH : RiemannHypothesis) (n : ℕ) (e w : ℕ → ℝ)
    (he : Monotone e) (h₀ : e 0 = 8) (hn : e n = 28.25) (hw : 0 ≤ w 0)
    (hband :
      ∀ i < n,
        ∀ y ∈ Set.Icc (e i) (e (i + 1)), w i ≤ Real.exp (y / 2) * finite027StairCorrelation y)
    (hbudget :
      (49.58 : ℝ) ≤ ∑ i ∈ Finset.range n, finite027UnsignedBand i (e i) (e (i + 1)) (w i)) :
    (72.22 : ℝ) ≤
      ∑ m ∈ Finset.Ioc 1 ⌊Real.exp 28.25⌋₊,
        (Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m)) *
          (ArithmeticFunction.vonMangoldt m / (m : ℝ)) := by
  let f (m : ℕ) :=
    (Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m)) *
      (ArithmeticFunction.vonMangoldt m / (m : ℝ))
  let k (i : ℕ) := ⌊Real.exp (e i)⌋₊
  have hm : Monotone k := fun _ _ h ↦ Nat.floor_mono (Real.exp_le_exp.mpr (he h))
  have hjoin := sum_ioc_partition (f := f) hm n
  have htail : (49.58 : ℝ) ≤ ∑ m ∈ Finset.Ioc (k 0) (k n), f m := by
    rw [hjoin]
    refine hbudget.trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hi' : 8 ≤ e i := h₀ ▸ he (Nat.zero_le i)
    apply unsigned_band_le hRH hi' (he (Nat.le_succ i)) _ (hband i (Finset.mem_range.mp hi))
    rintro rfl
    exact ⟨h₀, hw⟩
  have hk0 : k 0 = ⌊Real.exp 8⌋₊ := by
    unfold k; rw [h₀]
  have hkn : k n = ⌊Real.exp 28.25⌋₊ := by
    unfold k; rw [hn]
  rw [hk0, hkn] at htail
  have hprefix : (22.64 : ℝ) ≤ ∑ m ∈ Finset.Ioc 1 ⌊Real.exp 8⌋₊, f m :=
    finite027_small_sum_of_coarse finite027_coarse_prefix_bound finite027_coarse_variation_bound
      finite027_coarse_square_bound finite027_coarse_mass
  have hcut : 1 ≤ ⌊Real.exp 8⌋₊ := by
    rw [coarse_floor_exp_eight]; decide
  have hcut' : ⌊Real.exp 8⌋₊ ≤ ⌊Real.exp (28.25 : ℝ)⌋₊ :=
    Nat.floor_mono (Real.exp_le_exp.mpr (by norm_num only))
  change (72.22 : ℝ) ≤ ∑ m ∈ Finset.Ioc 1 ⌊Real.exp 28.25⌋₊, f m
  rw [← Finset.sum_Ioc_consecutive f hcut hcut']
  linarith only [hprefix, htail]

private def bandExpLo (k : ℕ) : ℚ :=
  (max 0 (Analysis.gammaExpTaylorLower ((k : ℚ) / 512) 16)) ^ 16

private def bandExpHi (k : ℕ) : ℚ :=
  (Analysis.gammaExpTaylorUpper ((k : ℚ) / 512)) ^ 16

private theorem band_exp_bounds {k : ℕ} (hk : k ≤ 452) :
    (bandExpLo k : ℝ) ≤ Real.exp (-((k : ℝ) / 16) / 2) ∧
      Real.exp (-((k : ℝ) / 16) / 2) ≤ (bandExpHi k : ℝ) := by
  let t : ℚ := (k : ℚ) / 512
  have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) (by norm_num only)
  have hq : (k : ℚ) ≤ 452 := by exact_mod_cast hk
  have hsize : t / (16 + 1 : ℕ) ≤ (1 / 2 : ℚ) := by
    change (k : ℚ) / 512 / 17 ≤ 1 / 2
    linarith only [hq]
  have hl := Analysis.gamma_exp_taylor_lower_valid ht hsize
  have hu := Analysis.gamma_exp_taylor_upper_valid ht
  have hp := Real.exp_pos (-(t : ℝ))
  have hpow : Real.exp (-(t : ℝ)) ^ 16 = Real.exp (-((k : ℝ) / 16) / 2) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    simp only [t, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Nat.cast_ofNat]
    ring
  simp only [bandExpLo, bandExpHi, Rat.cast_pow, Rat.cast_max, Rat.cast_zero]
  rw [← hpow]
  exact ⟨pow_le_pow_left₀ (le_max_left _ _) (max_le hp.le hl) _, pow_le_pow_left₀ hp.le hu _⟩

private def bandRatError (i a b : ℕ) : ℚ :=
  let A : ℚ := a / 16
  let B : ℚ := b / 16
  max 0 ((2 * A ^ 2 + 8 * A + 16) * bandExpHi a - (B ^ 2 + 8 * B + 16) * bandExpLo b) /
      (8 * (157 / 50)) +
    if i = 0 then 0.0047 else A ^ 2 * bandExpHi a / (8 * (157 / 50))

private theorem band_error_cast_le {i a b : ℕ} (ha : a ≤ 452) (hb : b ≤ 452) :
    unsignedBandError i ((a : ℝ) / 16) ((b : ℝ) / 16) ≤ (bandRatError i a b : ℝ) := by
  let A : ℝ := a / 16
  let B : ℝ := b / 16
  have hA : 0 ≤ A := div_nonneg (Nat.cast_nonneg _) (by norm_num only)
  have hB : 0 ≤ B := div_nonneg (Nat.cast_nonneg _) (by norm_num only)
  have hl : 0 ≤ 2 * A ^ 2 + 8 * A + 16 := by nlinarith only [hA, sq_nonneg A]
  have hr : 0 ≤ B ^ 2 + 8 * B + 16 := by nlinarith only [hB, sq_nonneg B]
  have hπ : (8 * (157 / 50) : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_d2]
  have hπ₀ : (0 : ℝ) < 8 * (157 / 50) := by norm_num only
  have heₐ := (band_exp_bounds ha).2
  have heᵦ := (band_exp_bounds hb).1
  have hspan :
    (2 * A ^ 2 + 8 * A + 16) * Real.exp (-A / 2) - (B ^ 2 + 8 * B + 16) * Real.exp (-B / 2) ≤
      max 0
        ((2 * A ^ 2 + 8 * A + 16) * (bandExpHi a : ℝ) - (B ^ 2 + 8 * B + 16) * (bandExpLo b : ℝ)) :=
    (sub_le_sub (mul_le_mul_of_nonneg_left heₐ hl) (mul_le_mul_of_nonneg_left heᵦ hr)).trans
      (le_max_right _ _)
  have hmain :
    unsignedSpanError A B ≤
      max 0
          ((2 * A ^ 2 + 8 * A + 16) * (bandExpHi a : ℝ) -
            (B ^ 2 + 8 * B + 16) * (bandExpLo b : ℝ)) /
        (8 * (157 / 50)) :=
    (div_le_div_of_nonneg_right hspan (hπ₀.trans_le hπ).le).trans
      (div_le_div_of_nonneg_left (le_max_left _ _) hπ₀ hπ)
  have hleft :
    A ^ 2 * Real.exp (-A / 2) / (8 * Real.pi) ≤ A ^ 2 * (bandExpHi a : ℝ) / (8 * (157 / 50)) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left heₐ (sq_nonneg A))
          (hπ₀.trans_le hπ).le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg A) ((Real.exp_pos _).le.trans heₐ)) hπ₀ hπ)
  by_cases hi : i = 0
  · simp only [unsignedBandError, bandRatError, ite_eq_left hi, Rat.cast_add, Rat.cast_div,
      Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_max, Rat.cast_zero, Rat.cast_ofNat,
      Rat.cast_natCast, Rat.cast_ofScientific]
    exact add_le_add hmain le_rfl
  · simp only [unsignedBandError, bandRatError, ite_eq_right hi, Rat.cast_add, Rat.cast_div,
      Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_max, Rat.cast_zero, Rat.cast_ofNat,
      Rat.cast_natCast]
    exact add_le_add hmain hleft

private def ratUnsignedBand (i a b : ℕ) (p : ℚ) : ℚ :=
  if 0 ≤ p then p * ((b : ℚ) / 16 - (a : ℚ) / 16 - bandRatError i a b)
  else p * ((b : ℚ) / 16 - (a : ℚ) / 16 + bandRatError i a b)

private theorem rat_unsigned_band_le {i a b : ℕ} (ha : a ≤ 452) (hb : b ≤ 452) (p : ℚ) :
    (ratUnsignedBand i a b p : ℝ) ≤
      finite027UnsignedBand i ((a : ℝ) / 16) ((b : ℝ) / 16) (p : ℝ) := by
  have h := band_error_cast_le (i := i) ha hb
  by_cases hp : 0 ≤ p
  · have hr : 0 ≤ (p : ℝ) := by exact_mod_cast hp
    simp only [ratUnsignedBand, finite027UnsignedBand, ite_eq_left hp, ite_eq_left hr, Rat.cast_mul,
      Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left h _) hr
  · have hr : ¬0 ≤ (p : ℝ) := fun h ↦ hp (by exact_mod_cast h)
    simp only [ratUnsignedBand, finite027UnsignedBand, ite_eq_right hp, ite_eq_right hr,
      Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
    exact mul_le_mul_of_nonpos_left (add_le_add le_rfl h) (le_of_not_ge hr)

/-- Band endpoints in units of one sixteenth. The last endpoint is repeated
on the remaining indices. -/
private def bandIndex (j : ℕ) : ℕ :=
  if j < 58 then
    min 452
      ((#[128, 278, 307, 322, 331, 338, 344, 349, 353, 356, 359, 362, 364, 366, 368, 370, 372, 374,
              376, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393,
              394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410,
              411, 412, 413, 414, 416, 423])[j]?.getD
        452)
  else 452

private def bandWeightTick (j : ℕ) : ℤ :=
  if j < 56 then
    (#[3069780, 3063791, 3052671, 3038870, 3021265, 2998659, 2972141, 2944077, 2917912, 2886351,
              2848282, 2818634, 2785040, 2746972, 2703837, 2654959, 2599587, 2536863, 2465736,
              2426643, 2384992, 2340646, 2293492, 2243450, 2190476, 2134566, 2075756, 2014112,
              1949730, 1882725, 1813229, 1741388, 1667366, 1591341, 1513515, 1434107, 1353361,
              1271543, 1188938, 1105856, 1022627, 939604, 857160, 775690, 695614, 617372, 541421,
              468218, 398236, 331978, 270010, 212971, 161578, 116562, 78563, 24920])[j]?.getD
        0 -
      1500
  else -7000

private theorem band_index_le (j : ℕ) : bandIndex j ≤ 452 := by
  unfold bandIndex
  split
  · exact min_le_left _ _
  · exact le_rfl

private theorem band_index_adjacent (j : Fin 58) : bandIndex j ≤ bandIndex (j.val + 1) := by
  fin_cases j <;> decide

private theorem band_index_mono : Monotone bandIndex := by
  apply monotone_nat_of_le_succ
  intro j
  by_cases hj : j < 58
  · exact band_index_adjacent ⟨j, hj⟩
  · have hs : ¬j + 1 < 58 := not_lt_of_ge ((le_of_not_gt hj).trans (Nat.le_succ j))
    simp only [bandIndex, ite_eq_right hj, ite_eq_right hs, le_refl]

/-- Logarithmic endpoints of the 58 rational unsigned staircase bands. -/
private noncomputable def finite027BandEdge (j : ℕ) : ℝ :=
  (bandIndex j : ℝ) / 16

/-- The rational lower weights proposed for the unsigned staircase bands. -/
private noncomputable def finite027BandWeight (j : ℕ) : ℝ :=
  (bandWeightTick j : ℝ) / 1000000

private def bandBudgetTick (j : ℕ) : ℤ :=
  ⌊100000000 *
      ratUnsignedBand j (bandIndex j) (bandIndex (j + 1)) ((bandWeightTick j : ℚ) / 1000000)⌋

private theorem band_budget_check : (4958000000 : ℤ) ≤ ∑ j ∈ Finset.range 58, bandBudgetTick j := by
  decide +kernel

private theorem band_budget_tick_le (j : ℕ) :
    (bandBudgetTick j : ℝ) / 100000000 ≤
      finite027UnsignedBand j (finite027BandEdge j) (finite027BandEdge (j + 1))
        (finite027BandWeight j) := by
  let q := ratUnsignedBand j (bandIndex j) (bandIndex (j + 1)) ((bandWeightTick j : ℚ) / 1000000)
  have hf := (Rat.cast_le (K := ℝ)).mpr (Int.floor_le (100000000 * q))
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_ofNat] at hf
  have ht : (bandBudgetTick j : ℝ) / 100000000 ≤ (q : ℝ) := by
    exact (div_le_iff₀ (by norm_num only)).mpr (hf.trans_eq (mul_comm _ _))
  have hr :=
    rat_unsigned_band_le (i := j) (band_index_le j) (band_index_le (j + 1))
      ((bandWeightTick j : ℚ) / 1000000)
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] at hr
  exact ht.trans hr

/-- Summing the 58 rational lower budgets gives at least 49.58, independently
of the remaining proofs of the pointwise correlation weights. -/
private theorem finite027_unsigned_partition_budget :
    (49.58 : ℝ) ≤
      ∑ j ∈ Finset.range 58,
        finite027UnsignedBand j (finite027BandEdge j) (finite027BandEdge (j + 1))
          (finite027BandWeight j) := by
  calc
    _ ≤ ((∑ j ∈ Finset.range 58, bandBudgetTick j : ℤ) : ℝ) / 100000000 := by
      have h : (4958000000 : ℝ) ≤ ↑(∑ j ∈ Finset.range 58, bandBudgetTick j : ℤ) := by
        exact_mod_cast band_budget_check
      apply (le_div_iff₀ (by norm_num only)).mpr
      norm_num only
      exact h
    _ ≤ _ := by
      rw [Int.cast_sum, Finset.sum_div]
      exact Finset.sum_le_sum fun j _ ↦ band_budget_tick_le j

private def cubicNegativeBlock (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 320, (-staircaseCubic (320 * (j + 9) + i)).toNat

set_option maxHeartbeats 1500000 in
-- Twelve kernel checks cover 320 samples each.
private theorem cubic_negative_block_zero (j : Fin 12) : cubicNegativeBlock j = 0 := by
  fin_cases j <;> decide +kernel

private theorem band_sample_nonneg {i : ℕ} (hi : 2880 ≤ i) : 0 ≤ finite027StairSample i := by
  by_cases he : i < 6720
  · have hlo : 9 ≤ i / 320 := (Nat.le_div_iff_mul_le (by decide : 0 < 320)).mpr hi
    have hhi : i / 320 < 21 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 320)).mpr he
    have hj : i / 320 - 9 < 12 :=
      Nat.lt_of_add_lt_add_right
        (show (i / 320 - 9) + 9 < 12 + 9 by
          rw [Nat.sub_add_cancel hlo]
          exact hhi)
    have hz := cubic_negative_block_zero ⟨i / 320 - 9, hj⟩
    have h :=
      Finset.single_le_sum (s := Finset.range 320) (f := fun r ↦
        (-staircaseCubic (320 * (i / 320 - 9 + 9) + r)).toNat) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.mod_lt i (by decide : 0 < 320)))
    change _ ≤ cubicNegativeBlock (i / 320 - 9) at h
    rw [hz, Nat.sub_add_cancel hlo, Nat.div_add_mod] at h
    rw [finite027StairSample, ite_eq_left (he.trans (by decide))]
    exact neg_nonpos.mp (Int.toNat_eq_zero.mp (Nat.eq_zero_of_le_zero h))
  · exact finite027_stair_nonneg_after (le_of_not_gt he)

private noncomputable def bandPrefix (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, (finite027StairSample i : ℝ) * Real.exp (-(i : ℝ) / 2560)

private theorem band_prefix_mono {m n : ℕ} (hmin : 2880 ≤ m) (hm : m ≤ n) :
    bandPrefix m ≤ bandPrefix n := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
  intro i _ hi
  have hmi : m ≤ i := le_of_not_gt (fun h ↦ hi (Finset.mem_range.mpr h))
  exact mul_nonneg (by exact_mod_cast band_sample_nonneg (hmin.trans hmi)) (Real.exp_pos _).le

private def bandPrefixSeed (j : ℕ) : PrefixWeight :=
  if 9 ≤ j ∧ j < 26 then
    let p :=
      (#[(3246524673581925, 3246524673584600), (2865047968600298, 2865047968603042),
              (2528395958045831, 2528395958048637), (2231301601482657, 2231301601485500),
              (1969116752040301, 1969116752043176), (1737739434502811, 1737739434505708),
              (1533549668447653, 1533549668450568), (1353352832364507, 1353352832367425),
              (1194329682665579, 1194329682668495), (1053992245617038, 1053992245619947),
              (930144892105041, 930144892107942), (820849986237408, 820849986240301),
              (724397570340960, 724397570343835), (639278612065541, 639278612068397),
              (564161395036262, 564161395039097), (497870683677144, 497870683679961),
              (439369336232603, 439369336235404)])[j - 9]?.getD
        (0, 0)
    ⟨p.1, p.2⟩
  else prefixWeight (320 * j)

set_option maxHeartbeats 1000000 in
-- Seventeen seeds are checked once, so the later band checks evaluate short scans.
private theorem band_seed_fields (j : Fin 17) :
    let k := j.val + 9
    (bandPrefixSeed k).lower = (prefixWeight (320 * k)).lower ∧
      (bandPrefixSeed k).upper = (prefixWeight (320 * k)).upper := by
  fin_cases j <;> decide +kernel

private theorem band_seed_eq (j : ℕ) : bandPrefixSeed j = prefixWeight (320 * j) := by
  by_cases h : 9 ≤ j ∧ j < 26
  · have hj : j - 9 < 17 := by
      exact
        Nat.lt_of_add_lt_add_right
          (show (j - 9) + 9 < 17 + 9 by
            rw [Nat.sub_add_cancel h.1]
            exact h.2)
    have hs := band_seed_fields ⟨j - 9, hj⟩
    dsimp only at hs
    rw [Nat.sub_add_cancel h.1] at hs
    calc
      _ = PrefixWeight.mk (bandPrefixSeed j).lower (bandPrefixSeed j).upper := rfl
      _ = PrefixWeight.mk (prefixWeight (320 * j)).lower (prefixWeight (320 * j)).upper := by
        rw [hs.1, hs.2]
      _ = _ := rfl
  · rw [bandPrefixSeed, ite_eq_right h]

private def bandPartialTick (a : ℕ) (w : PrefixWeight) : ℕ → ℤ
  | 0 => 0
  | n + 1 => prefixSignedTick (staircaseCubic a) w + bandPartialTick (a + 1) (prefixNextWeight w) n

private theorem band_partial_tick_eq (a n : ℕ) :
    bandPartialTick a (prefixWeight a) n =
      ∑ i ∈ Finset.range n, prefixSignedTick (staircaseCubic (a + i)) (prefixWeight (a + i)) := by
  induction n generalizing a with
  | zero => exact (Finset.sum_range_zero _).symm
  | succ n ih =>
    rw [bandPartialTick, ← prefixWeight, ih, Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.add_right_comm a 1, Nat.add_assoc, add_comm]

private def cubicPrefixTick (m : ℕ) : ℤ :=
  (∑ j ∈ Finset.range (m / 320), (prefixSliceData j).1) +
    bandPartialTick (320 * (m / 320)) (bandPrefixSeed (m / 320)) (m % 320)

private theorem cubic_prefix_tick_eq {m : ℕ} (hm : m ≤ 8320) :
    cubicPrefixTick m =
      ∑ i ∈ Finset.range m, prefixSignedTick (staircaseCubic i) (prefixWeight i) := by
  have hq : m / 320 ≤ 26 := Nat.div_le_of_le_mul (by simpa only using hm)
  unfold cubicPrefixTick
  rw [← prefix_signed_sum_eq hq, band_seed_eq, band_partial_tick_eq]
  change _ + (∑ i ∈ Finset.range (m % 320), _) = _
  rw [← Finset.sum_range_add, Nat.div_add_mod]

private theorem cubic_prefix_tick_le {m : ℕ} (hm : m ≤ 8320) :
    (cubicPrefixTick m : ℝ) / 10000000000000000 ≤ bandPrefix m := by
  rw [cubic_prefix_tick_eq hm, Int.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  have hii := (Finset.mem_range.mp hi).trans_le hm
  rw [finite027StairSample, ite_eq_left hii]
  exact prefix_signed_tick_le i (staircaseCubic i)

private def bandTailLength (b : ℕ) : ℕ :=
  80 * (348 - b)

private def bandTailExpCap (b : ℕ) : ℚ :=
  min 1 (bandExpHi (2 * (348 - b)))

private theorem band_tail_length_eq (b : ℕ) : 36160 - 80 * b - 8320 = bandTailLength b := by
  unfold bandTailLength
  rw [show (36160 : ℕ) = 80 * 452 by decide, show (8320 : ℕ) = 80 * 104 by decide, ←
    Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib, Nat.sub_sub, Nat.add_comm b 104, ←
    Nat.sub_sub]

private theorem band_tail_exp_cap {b : ℕ} (hb : 128 ≤ b) :
    Real.exp (-(bandTailLength b : ℝ) / 1280) ≤ (bandTailExpCap b : ℝ) := by
  have hcap : 2 * (348 - b) ≤ 452 :=
    (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left hb 348)).trans (by decide)
  have h := (band_exp_bounds hcap).2
  unfold bandTailExpCap
  rw [Rat.cast_min, Rat.cast_one]
  apply le_min
  · exact
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num only))
  · convert h using 2
    simp only [bandTailLength, Nat.cast_mul, Nat.cast_ofNat]
    ring

private def bandPrefixFloor (b : ℕ) : ℚ :=
  let m := 36160 - 80 * b
  (cubicPrefixTick (min 8320 m) : ℚ) / (1280 * 10 ^ 31) +
    (11800000000000 * (1280 * (1 - bandTailExpCap b)) - 4000000 * (bandTailLength b : ℚ)) /
      (1280 * 10 ^ 15)

private theorem band_prefix_floor_le {b : ℕ} (hb : 128 ≤ b) :
    (bandPrefixFloor b : ℝ) * (1280 * 10 ^ 15) ≤ bandPrefix (36160 - 80 * b) := by
  let m := 36160 - 80 * b
  have hc := cubic_prefix_tick_le (min_le_left 8320 m)
  have hcap : (bandTailExpCap b : ℝ) ≤ 1 := by
    exact_mod_cast (min_le_left 1 (bandExpHi (2 * (348 - b))))
  have ht := staircase_signed_tail_from_cap (band_tail_exp_cap hb) hcap
  have hs :
    bandPrefix m =
      bandPrefix (min 8320 m) +
        ∑ i ∈ Finset.range (bandTailLength b),
          (finite027StairSample (8320 + i) : ℝ) * Real.exp (-((8320 + i : ℕ) : ℝ) / 2560) := by
    by_cases h : m ≤ 8320
    · have hzero : bandTailLength b = 0 :=
        (band_tail_length_eq b).symm.trans (Nat.sub_eq_zero_of_le h)
      rw [min_eq_right h, hzero, Finset.sum_range_zero, add_zero]
    · have he : 8320 + bandTailLength b = m := by
        rw [← band_tail_length_eq]
        exact Nat.add_sub_of_le (le_of_not_ge h)
      rw [min_eq_left (le_of_not_ge h)]
      unfold bandPrefix
      exact
        he ▸
          (Finset.sum_range_add (f := fun i ↦
            (finite027StairSample i : ℝ) * Real.exp (-(i : ℝ) / 2560)) 8320 (bandTailLength b))
  change _ ≤ bandPrefix m
  rw [hs]
  unfold bandPrefixFloor
  push_cast only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_intCast, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat]
  linarith only [hc, ht]

private def bandMassSlices (a : ℕ) : ℕ :=
  (36160 - 80 * a + 319) / 320

private def bandMassCap (a : ℕ) : ℚ :=
  if 36160 - 80 * a ≤ 8320 then
    ((∑ j ∈ Finset.range (bandMassSlices a), (prefixSliceData j).2 : ℕ) : ℚ) / (1280 * 10 ^ 15)
  else 3.4

private theorem abs_prefix_of_slices {q : ℕ} (hq : q ≤ 26) :
    ∑ i ∈ Finset.range (320 * q), |(finite027StairSample i : ℝ)| =
      ((∑ j ∈ Finset.range q, (prefixSliceData j).2 : ℕ) : ℝ) := by
  rw [← prefix_mass_sum_eq hq, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hii := (Finset.mem_range.mp hi).trans_le (Nat.mul_le_mul_left 320 hq)
  rw [finite027StairSample, ite_eq_left hii, Nat.cast_natAbs, Int.cast_abs]

private theorem mass_slices_cover (m : ℕ) : m ≤ 320 * ((m + 319) / 320) := by
  have h :=
    Nat.add_lt_add_left (Nat.mod_lt (m + 319) (by decide : 0 < 320)) (320 * ((m + 319) / 320))
  rw [Nat.div_add_mod, show (320 : ℕ) = 319 + 1 by decide, ← Nat.add_assoc] at h
  exact
    Nat.le_of_lt_succ
      (Nat.lt_of_add_lt_add_right
        (by simpa only [Nat.add_right_comm (320 * ((m + 319) / 320)) 319 1] using h))

private theorem band_mass_cap {a k : ℕ} (h : 80 * a ≤ k) :
    (∑ i ∈ Finset.range (36160 - k), |(finite027StairSample i : ℝ)|) ≤
      (bandMassCap a : ℝ) * (1280 * 10 ^ 15) := by
  have hm := Nat.sub_le_sub_left h 36160
  by_cases hshort : 36160 - 80 * a ≤ 8320
  · have hq : bandMassSlices a ≤ 26 :=
      Nat.le_of_lt_succ
        ((Nat.div_lt_iff_lt_mul (by decide : 0 < 320)).mpr
          ((Nat.add_le_add_right hshort 319).trans_lt (by decide)))
    have hcap :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hm.trans (mass_slices_cover _)))
        (f := fun i ↦ |(finite027StairSample i : ℝ)|) (fun _ _ _ ↦ abs_nonneg _)
    change _ ≤ ∑ i ∈ Finset.range (320 * bandMassSlices a), |(finite027StairSample i : ℝ)| at hcap
    rw [abs_prefix_of_slices hq] at hcap
    simp only [bandMassCap, ite_eq_left hshort, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_ofNat]
    linarith only [hcap]
  · have hsubset :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le 36160 k)) (f := fun i ↦
        |(finite027StairSample i : ℝ)|) (fun _ _ _ ↦ abs_nonneg _)
    simp only [bandMassCap, ite_eq_right hshort, Rat.cast_ofScientific]
    exact hsubset.trans staircase_absolute_mass

private def bandLagFloor (a b : ℕ) : ℚ :=
  7.856 * bandPrefixFloor b - 0.000000004 * bandMassCap a / bandExpLo b

private theorem band_exp_upper {b k : ℕ} (hb : b ≤ 452) (hE : 0 < bandExpLo b) (hk : k ≤ 80 * b) :
    Real.exp ((k : ℝ) / 2560) ≤ (bandExpLo b : ℝ)⁻¹ := by
  have hlow := (band_exp_bounds hb).1
  have hR : (k : ℝ) ≤ (80 : ℝ) * b := by exact_mod_cast hk
  have he := (inv_le_inv₀ ((Real.exp_pos _)) ((Rat.cast_pos (K := ℝ)).mpr hE)).mpr hlow
  rw [← Real.exp_neg] at he
  exact (Real.exp_le_exp.mpr (by linarith only [hR])).trans he

private theorem band_lag_floor_le {a b k : ℕ} (ha : 128 ≤ a) (hab : a ≤ b) (hb : b ≤ 416)
    (hE : 0 < bandExpLo b) (hP : 0 ≤ bandPrefixFloor b) (hl : 80 * a ≤ k) (hu : k ≤ 80 * b) :
    (bandLagFloor a b : ℝ) ≤
      Real.exp ((k : ℝ) / 2560) * finite027StairCorrelation ((k : ℝ) / 1280) := by
  have hk₀ : 8320 ≤ k := (by decide : 8320 ≤ 80 * 128).trans ((Nat.mul_le_mul_left 80 ha).trans hl)
  have hk₁ : k < 36160 := (hu.trans (Nat.mul_le_mul_left 80 hb)).trans_lt (by decide)
  have hmin : 2880 ≤ 36160 - 80 * b := Nat.sub_le_sub_left (Nat.mul_le_mul_left 80 hb) 36160
  have hpre :=
    (band_prefix_floor_le (ha.trans hab)).trans
      (band_prefix_mono hmin (Nat.sub_le_sub_left hu 36160))
  have hP' : 0 ≤ (bandPrefixFloor b : ℝ) := (Rat.cast_nonneg (K := ℝ)).mpr hP
  have hs :
    (7.856 * (bandPrefixFloor b : ℝ)) ≤
      (304665448000000 * Real.exp (8320 / 2560 : ℝ)) * bandPrefix (36160 - k) /
        (1280 * 10 ^ 30) := by
    apply (le_div_iff₀ (by norm_num only)).mpr
    have h :=
      mul_le_mul finite027_lag_scale_lower hpre (mul_nonneg hP' (by norm_num only))
        (mul_nonneg (by norm_num only) (Real.exp_pos _).le)
    refine (le_of_eq ?_).trans h
    ring
  have hm := band_mass_cap hl
  have hM :=
    Finset.sum_nonneg (s := Finset.range (36160 - k)) (f := fun i ↦ |(finite027StairSample i : ℝ)|)
      (fun i _ ↦ abs_nonneg _)
  have he := band_exp_upper (hb.trans (by decide)) hE hu
  have herr :
    (4000000 * Real.exp ((k : ℝ) / 2560)) *
          (∑ i ∈ Finset.range (36160 - k), |(finite027StairSample i : ℝ)|) /
        (1280 * 10 ^ 30) ≤
      0.000000004 * (bandMassCap a : ℝ) / (bandExpLo b : ℝ) := by
    apply (div_le_iff₀ (by norm_num only)).mpr
    have hnonneg := inv_nonneg.mpr ((Rat.cast_nonneg (K := ℝ)).mpr hE.le)
    have h := mul_le_mul he hm hM hnonneg
    calc
      _ =
          4000000 *
            (Real.exp ((k : ℝ) / 2560) *
              (∑ i ∈ Finset.range (36160 - k), |(finite027StairSample i : ℝ)|)) :=
        by ring
      _ ≤ 4000000 * ((bandExpLo b : ℝ)⁻¹ * ((bandMassCap a : ℝ) * (1280 * 10 ^ 15))) :=
        mul_le_mul_of_nonneg_left h (by norm_num only)
      _ = _ := by ring
  have hlag := (abs_le.mp (finite027_stair_lag_error hk₀ hk₁)).1
  simp only [bandLagFloor, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_ofScientific]
  change
    -_ ≤
      _ -
        (304665448000000 * Real.exp (8320 / 2560 : ℝ)) * bandPrefix (36160 - k) /
          (1280 * 10 ^ 30) at hlag
  linarith only [hlag, hs, herr]

private theorem positive_weighted_band {a b : ℕ} {c : ℝ} (hb : b ≤ 36160) (hc : 0 ≤ c)
    (hgrid :
      ∀ k,
        a ≤ k → k ≤ b → c ≤ Real.exp ((k : ℝ) / 2560) * finite027StairCorrelation ((k : ℝ) / 1280))
    {y : ℝ} (hy : y ∈ Set.Icc ((a : ℝ) / 1280) ((b : ℝ) / 1280)) :
    c ≤ Real.exp (y / 2) * finite027StairCorrelation y := by
  rcases eq_or_lt_of_le hy.2 with he | hlt
  · have hab : a ≤ b := by
      have hr : (a : ℝ) ≤ b := by linarith only [hy.1, he]
      exact_mod_cast hr
    rw [he, show (b : ℝ) / 1280 / 2 = b / 2560 by ring]
    exact hgrid b hab le_rfl
  let k := ⌊1280 * y⌋₊
  let t := 1280 * y - (k : ℝ)
  have hy₀ := (div_nonneg (Nat.cast_nonneg a) (by norm_num only : (0 : ℝ) ≤ 1280)).trans hy.1
  have hx : 0 ≤ 1280 * y := mul_nonneg (by norm_num only) hy₀
  have hka : a ≤ k := (Nat.le_floor_iff hx).mpr (by linarith only [hy.1])
  have hkb : k < b := (Nat.floor_lt hx).mpr (by linarith only [hlt])
  have ht₀ : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hx)
  have ht₁ : t ≤ 1 := by
    dsimp only [t, k]
    linarith only [Nat.lt_floor_add_one (1280 * y)]
  have h₀ := hgrid k hka hkb.le
  have h₁ := hgrid (k + 1) (hka.trans (Nat.le_succ _)) hkb
  simp only [Nat.cast_add, Nat.cast_one] at h₁
  have hcell := finite027_weighted_corr_cell_lower (hkb.trans_le hb) ht₀ ht₁ hc h₀ h₁
  have he : (1 / 1280 : ℝ) * ((k : ℝ) + t) = y := by
    dsimp only [t]; ring
  have hE : ((k : ℝ) + t) / 2560 = y / 2 := by linarith only [he]
  rw [hE, he] at hcell
  exact hcell

set_option maxHeartbeats 5000000 in
-- Check 56 endpoint budgets against the certified signed-prefix and error caps.
private theorem band_lag_check (j : Fin 56) :
    0 < bandExpLo (bandIndex (j.val + 1)) ∧
      0 ≤ bandPrefixFloor (bandIndex (j.val + 1)) ∧
      0 ≤ bandWeightTick j ∧
      (bandWeightTick j : ℚ) / 1000000 ≤ bandLagFloor (bandIndex j) (bandIndex (j.val + 1)) := by
  fin_cases j <;> decide +kernel

private theorem band_weights_certified {j : ℕ} {y : ℝ}
    (hy : y ∈ Set.Icc (finite027BandEdge j) (finite027BandEdge (j + 1))) :
    finite027BandWeight j ≤ Real.exp (y / 2) * finite027StairCorrelation y := by
  by_cases he : j < 56
  · obtain ⟨hE, hP, hw, hlag⟩ := band_lag_check ⟨j, he⟩
    have hpos : 0 ≤ finite027BandWeight j := div_nonneg (by exact_mod_cast hw) (by norm_num only)
    have htop : bandIndex (j + 1) ≤ 416 := (band_index_mono he).trans (by decide)
    apply
      positive_weighted_band (a := 80 * bandIndex j) (b := 80 * bandIndex (j + 1))
        ((Nat.mul_le_mul_left 80 htop).trans (by decide)) hpos
    · intro k hk₀ hk₁
      have hlo : 128 ≤ bandIndex j :=
        (by decide : 128 ≤ bandIndex 0).trans (band_index_mono (Nat.zero_le j))
      have hw' := (Rat.cast_le (K := ℝ)).mpr hlag
      simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] at hw'
      exact hw'.trans (band_lag_floor_le hlo (band_index_mono (Nat.le_succ _)) htop hE hP hk₀ hk₁)
    · simpa only [Nat.cast_mul, Nat.cast_ofNat,
        show ∀ x : ℝ, 80 * x / 1280 = x / 16 from fun x ↦ by ring, finite027BandEdge] using hy
  · have h := band_index_mono (le_of_not_gt he)
    have h416 : bandIndex 56 = 416 := by decide
    rw [h416] at h
    have hR : (416 : ℝ) ≤ bandIndex j := by exact_mod_cast h
    have hy' : (23 : ℝ) ≤ y :=
      (show (23 : ℝ) ≤ 416 / 16 by norm_num only).trans
        ((div_le_div_of_nonneg_right hR (by norm_num only)).trans hy.1)
    have hweight : bandWeightTick j = -7000 := by simp only [bandWeightTick, ite_eq_right he]
    rw [finite027BandWeight, hweight, Int.cast_neg, Int.cast_ofNat,
      show (-7000 / 1000000 : ℝ) = -0.007 by norm_num only]
    exact (finite027_weighted_corr_tail_floor hy').le

/-- Under RH, the unsigned Mangoldt sum of the weighted staircase
correlation through exp(28.25) is at least 72.22. The coarse prefix and
the 58 certified bands supply the two parts of the sum. This controls
the signed three-character correction in the finite 0.27 bound. -/
public theorem finite027_unsigned_mass (hRH : RiemannHypothesis) :
    (72.22 : ℝ) ≤
      ∑ m ∈ Finset.Ioc 1 ⌊Real.exp 28.25⌋₊,
        (Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m)) *
          (ArithmeticFunction.vonMangoldt m / (m : ℝ)) := by
  have hm : Monotone finite027BandEdge := fun _ _ h ↦
    div_le_div_of_nonneg_right (by exact_mod_cast band_index_mono h) (by norm_num only)
  have hfirst : bandIndex 0 = 128 := by decide
  have hlast : bandIndex 58 = 452 := by decide
  have hweight : bandWeightTick 0 = 3068280 := by decide
  exact
    finite027_unsigned_mass_of_bands hRH 58 _ _ hm
      (by norm_num only [finite027BandEdge, hfirst, Nat.cast_ofNat])
      (by norm_num only [finite027BandEdge, hlast, Nat.cast_ofNat])
      (by norm_num only [finite027BandWeight, hweight, Int.cast_ofNat])
      (fun _ _ _ hy ↦ band_weights_certified hy) finite027_unsigned_partition_budget

/-- For an odd uniform Korselt triple in the logarithmic interval
`[245354, 300000]` that passes the prime bases through `0.27 * (log n)^2`,
the certified unsigned mass and the overlap bound control the signed
three-character correction. This supplies the correlation term in the
finite staircase comparison. -/
public theorem finite027_ukt_corr {n p q r : ℕ} [NeZero n] [NeZero p] [NeZero q] [NeZero r]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) (hRH : RiemannHypothesis)
    (hL : Real.log n ∈ Set.Icc (245354 : ℝ) 300000) :
    let X : ℝ := 0.27 * Real.log n ^ 2
    let P (m : ℕ) := Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m)
    (∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) →
      -2 *
          (∑ m ∈ Finset.Ioc 1 ⌊Real.exp 28.25⌋₊,
            (splinePairTrace hp hq hr m * P m) * (ArithmeticFunction.vonMangoldt m / (m : ℝ))) ≤
        -144.44 + (8 / 3) * finite027Rho (Real.log X) := by
  intro X P hpass
  have htrace m : splinePairTrace hp hq hr m ∈ Set.Icc (-1 / 3 : ℝ) 1 :=
    Set.mem_Icc.mpr (spline_pair_trace_bounds hp hq hr m)
  have hX : 0 < X :=
    (by norm_num only : (0 : ℝ) < 406340450883 / 25).trans_le (finite027_cutoff_band hL).1
  have htest m (hm : m ∈ Finset.Ioc 1 ⌊X⌋₊) : splinePairTrace hp hq hr m = 1 := by
    obtain ⟨h₀, h₁⟩ := Finset.mem_Ioc.mp hm
    exact
      spline_pair_trace_one hn ho hu hprod hp hq hr hpass (zero_lt_one.trans h₀)
        ((Nat.cast_le.mpr h₁).trans (Nat.floor_le hX.le))
  exact finite027_signed_corr_of_unsigned hRH hL htrace htest (finite027_unsigned_mass hRH)

end PseudoPrime.PrimeTestBounds.MillerRabin
