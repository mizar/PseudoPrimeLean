/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairWeightBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairWeightBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairDrops
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStaircaseTest
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.ExtendedSieve
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.Scan

/-! # Integer enclosures for quarter staircase interpolation and weights -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem quarter_lag_origin_pos : 0 < quarterLag 0 := by
  have h := quarter_lag_eq 0
  simp only [Nat.sub_zero, add_zero, ← pow_two] at h
  have hr := congrArg (fun n : ℤ ↦ (n : ℝ)) h
  simp only [Int.cast_natCast, Int.cast_sum, Int.cast_pow] at hr
  exact Nat.cast_pos.mp (hr.symm ▸ quarter_square_mass_pos)

/-- In cell `k`, use the common denominator `G * quarterLag 0` for
the exact interpolated value at `x / G`. The numerator is affine in `x`. -/
private def quarterAffineNumerator (G : ℤ) (k : ℕ) (x : ℤ) : ℤ :=
  let t := 50 * x - G * k
  (G - t) * quarterLag k + t * quarterLag (k + 1)

private theorem quarter_affine_eq {k : ℕ} (hk : k < 700) {x : ℝ} (h₀ : 0 ≤ 50 * x - k)
    (h₁ : 50 * x - k ≤ 1) :
    quarterStairTest x =
      ((quarterLag k : ℝ) + (50 * x - k) * ((quarterLag (k + 1) : ℝ) - quarterLag k)) /
        quarterLag 0 := by
  have h := quarter_stair_test_cell hk h₀ h₁
  rw [show ((k : ℝ) + (50 * x - k)) / 50 = x by ring, quarter_knot_eq_lag, quarter_knot_eq_lag] at h
  simp only [Rat.cast_div, Rat.cast_natCast, ← mul_div_assoc, ← add_div] at h
  rw [h]
  congr 1
  ring

private theorem quarter_affine_tick {G x : ℤ} (hG : 0 < G) (k : ℕ) :
    (quarterAffineNumerator G k x : ℝ) / (G * (quarterLag 0 : ℝ)) =
      ((quarterLag k : ℝ) + (50 * ((x : ℝ) / G) - k) * ((quarterLag (k + 1) : ℝ) - quarterLag k)) /
        quarterLag 0 := by
  have hG' : (G : ℝ) ≠ 0 := (Int.cast_pos.mpr hG).ne'
  have hS : (quarterLag 0 : ℝ) ≠ 0 := (Nat.cast_pos.mpr quarter_lag_origin_pos).ne'
  simp only [quarterAffineNumerator, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat]
  rw [← div_div, div_left_inj₀ hS, div_eq_iff hG', add_mul, mul_right_comm (_ - _),
    sub_mul _ _ (G : ℝ), mul_assoc (50 : ℝ), div_mul_cancel₀ _ hG']
  ring

/-- An affine function on a real interval is bounded by the smaller and
larger of its endpoint values. The sign of the slope decides their order. -/
private theorem quarter_affine_between {a b u v x : ℝ} (hu : u ≤ x) (hv : x ≤ v) :
    min (a + u * b) (a + v * b) ≤ a + x * b ∧ a + x * b ≤ max (a + u * b) (a + v * b) := by
  rcases le_total 0 b with hb | hb
  · exact
      ⟨(min_le_left _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_right hu hb) _),
        (add_le_add_right (mul_le_mul_of_nonneg_right hv hb) _).trans (le_max_right _ _)⟩
  · exact
      ⟨(min_le_right _ _).trans (add_le_add_right (mul_le_mul_of_nonpos_right hv hb) _),
        (add_le_add_right (mul_le_mul_of_nonpos_right hu hb) _).trans (le_max_left _ _)⟩

/-- A logarithm interval contained in cell `k` encloses the kernel value
between the two exact integer endpoint evaluations at scale `G * quarterLag 0`. -/
private theorem quarter_cell_enclosure {G : ℤ} (hG : 0 < G) {k : ℕ} (hk : k < 700)
    {I : Analysis.IntegerInterval} {x : ℝ} (hx : I.Contains G x) (hlo : G * k ≤ 50 * I.lower)
    (hhi : 50 * I.upper ≤ G * (k + 1 : ℕ)) :
    (⟨min (quarterAffineNumerator G k I.lower) (quarterAffineNumerator G k I.upper),
            max (quarterAffineNumerator G k I.lower) (quarterAffineNumerator G k I.upper)⟩ :
          Analysis.IntegerInterval).Contains
      (G * quarterLag 0) (quarterStairTest x) := by
  have hG' : (0 : ℝ) < G := Int.cast_pos.mpr hG
  have hS : (0 : ℝ) < quarterLag 0 := Nat.cast_pos.mpr quarter_lag_origin_pos
  have hl :=
    (le_div_iff₀ hG').mpr
      (show (k : ℝ) * G ≤ 50 * (I.lower : ℝ) by exact_mod_cast (mul_comm G (k : ℤ) ▸ hlo))
  have hu :=
    (div_le_iff₀ hG').mpr
      (show 50 * (I.upper : ℝ) ≤ (k + 1 : ℝ) * G by
        exact_mod_cast (mul_comm G ((k + 1 : ℕ) : ℤ) ▸ hhi))
  have hleft := mul_le_mul_of_nonneg_left hx.1 (by norm_num only : (0 : ℝ) ≤ 50)
  have hright := mul_le_mul_of_nonneg_left hx.2 (by norm_num only : (0 : ℝ) ≤ 50)
  have ht₀ : 0 ≤ 50 * x - k := by linarith only [hl, hleft, mul_div_assoc 50 (I.lower : ℝ) G]
  have ht₁ : 50 * x - k ≤ 1 := by linarith only [hu, hright, mul_div_assoc 50 (I.upper : ℝ) G]
  have hb :=
    quarter_affine_between (a := (quarterLag k : ℝ)) (b := (quarterLag (k + 1) : ℝ) - quarterLag k)
      (sub_le_sub_right hleft (k : ℝ)) (sub_le_sub_right hright (k : ℝ))
  rw [quarter_affine_eq hk ht₀ ht₁]
  have hden : (0 : ℝ) ≤ (G : ℝ) * quarterLag 0 := mul_nonneg hG'.le hS.le
  simp only [Analysis.IntegerInterval.Contains, Int.cast_mul, Int.cast_natCast,
    (Int.cast_mono (R := ℝ)).map_min, (Int.cast_mono (R := ℝ)).map_max, ← min_div_div_right hden,
    ← max_div_div_right hden, quarter_affine_tick hG]
  rw [min_div_div_right hS.le, max_div_div_right hS.le]
  exact ⟨div_le_div_of_nonneg_right hb.1 hS.le, div_le_div_of_nonneg_right hb.2 hS.le⟩

/-- Evaluate both endpoint numerators when the interval lies in one cell.
Use exact zero beyond the support and the global bounds if it straddles a knot. -/
private def quarterKernelTicks (G : ℤ) (I : Analysis.IntegerInterval) : Analysis.IntegerInterval :=
  let k := (50 * I.lower).toNat / G.toNat
  if G * 14 ≤ I.lower then ⟨0, 0⟩
  else
    if k < 700 ∧ G * k ≤ 50 * I.lower ∧ 50 * I.upper ≤ G * (k + 1 : ℕ) then
      let l := quarterAffineNumerator G k I.lower
      let u := quarterAffineNumerator G k I.upper
      ⟨min l u, max l u⟩
    else ⟨0, G * quarterLag 0⟩

private theorem quarter_test_nonneg (x : ℝ) : 0 ≤ quarterStairTest x :=
  quarter_stair_test_regular.2.2.2.2.1 x

private theorem quarter_kernel_ticks_sound {G : ℤ} (hG : 0 < G) {I : Analysis.IntegerInterval}
    {x : ℝ} (hx : I.Contains G x) :
    (quarterKernelTicks G I).Contains (G * quarterLag 0) (quarterStairTest x) := by
  have hG' : (0 : ℝ) < G := Int.cast_pos.mpr hG
  have hS : (0 : ℝ) < quarterLag 0 := Nat.cast_pos.mpr quarter_lag_origin_pos
  unfold quarterKernelTicks
  dsimp only
  split
  · rename_i htail
    have hx' : 14 ≤ x :=
      ((le_div_iff₀ hG').mpr (by exact_mod_cast (mul_comm G (14 : ℤ) ▸ htail))).trans hx.1
    have hz : quarterStairTest x = 0 := by
      unfold quarterStairTest
      exact
        grid_correlation_zero (by norm_num only) _
          (by
            norm_num only; exact hx'.trans (le_abs_self _))
    simp only [Analysis.IntegerInterval.Contains, hz, Int.cast_zero, zero_div, le_refl, and_self]
  · split
    · rename_i hc
      exact quarter_cell_enclosure hG hc.1 hx hc.2.1 hc.2.2
    · have hu : quarterStairTest x ≤ 1 := by
        unfold quarterStairTest
        exact grid_correlation_le_one (by norm_num only) quarter_square_mass_pos x
      have hn : ((G * (quarterLag 0 : ℤ) : ℤ) : ℝ) ≠ 0 :=
        (Int.cast_pos.mpr (mul_pos hG (Int.natCast_pos.mpr quarter_lag_origin_pos))).ne'
      simpa only [Analysis.IntegerInterval.Contains, Int.cast_zero, zero_div, div_self hn] using
        And.intro (quarter_test_nonneg x) hu

/-- Round each weight outwards once. The two products use the corresponding
logarithm and kernel endpoints and the opposite square root endpoint. -/
private def quarterRoundedWeight (L K : Analysis.IntegerInterval) (r : ℕ) :
    Analysis.IntegerInterval :=
  let S : ℤ := quarterLag 0
  ⟨2 * (max 0 L.lower) * (max 0 K.lower) / ((r + 1 : ℕ) * S),
    -((-(2 * L.upper * K.upper)) / (r * S))⟩

private theorem quarter_round_ratios {G a b c d : ℤ} (hG : 0 < G) (hc : 0 < c) (hd : 0 < d) {x : ℝ}
    (h₀ : (a : ℝ) / c / G ≤ x) (h₁ : x ≤ (b : ℝ) / d / G) :
    (⟨a / c, -((-b) / d)⟩ : Analysis.IntegerInterval).Contains G x := by
  have hG' : (0 : ℝ) ≤ G := (Int.cast_pos.mpr hG).le
  have hlo := (Analysis.round_corner hc (l := a) (u := a) le_rfl le_rfl).1
  have hhi := (Analysis.round_corner hd (l := b) (u := b) le_rfl le_rfl).2
  have hlo' :=
    (le_div_iff₀ (Int.cast_pos.mpr hc)).mpr
      (by simpa only [Int.cast_mul] using (Int.cast_le (R := ℝ)).mpr hlo)
  have hhi' :=
    (div_le_iff₀ (Int.cast_pos.mpr hd)).mpr
      (by simpa only [Int.cast_mul] using (Int.cast_le (R := ℝ)).mpr hhi)
  exact
    ⟨(div_le_div_of_nonneg_right hlo' hG').trans h₀, h₁.trans (div_le_div_of_nonneg_right hhi' hG')⟩

private theorem quarter_ratio_eq {G S r : ℝ} (hG : G ≠ 0) (hS : S ≠ 0) (hr : r ≠ 0) (l k : ℝ) :
    2 * (l / G) * (k / (G * S)) / (r / G) = (2 * l * k) / (r * S) / G := by
  rw [div_div_eq_mul_div, mul_right_comm _ (k / _) G, mul_assoc _ (l / G), div_mul_cancel₀ _ hG, ←
    mul_div_assoc, div_div, div_div,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hG hS) hr) (mul_ne_zero (mul_ne_zero hr hS) hG)]
  ring

private theorem quarter_round_weight_sound {G : ℤ} (hG : 0 < G) {L K : Analysis.IntegerInterval}
    {r : ℕ} (hr : 0 < r) {p f s : ℝ} (hp : 0 ≤ p) (hf : 0 ≤ f) (hL : L.Contains G p)
    (hK : K.Contains (G * quarterLag 0) f) (hs₀ : (r : ℝ) / (G : ℝ) ≤ s)
    (hs₁ : s ≤ ((r + 1 : ℕ) : ℝ) / (G : ℝ)) :
    (quarterRoundedWeight L K r).Contains G (2 * (p / s) * f) := by
  let S : ℤ := quarterLag 0
  have hS : 0 < S := Int.natCast_pos.mpr quarter_lag_origin_pos
  have hG' : (0 : ℝ) < G := Int.cast_pos.mpr hG
  have hS' : (0 : ℝ) < S := Int.cast_pos.mpr hS
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr₁ : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hgs : (0 : ℝ) < (G : ℝ) * (S : ℝ) := mul_pos hG' hS'
  have hs : 0 < s := (div_pos hr' hG').trans_le hs₀
  have hl : ((max 0 L.lower : ℤ) : ℝ) / (G : ℝ) ≤ p := by
    rw [(Int.cast_mono (R := ℝ)).map_max, ← max_div_div_right hG'.le, Int.cast_zero, zero_div]
    exact max_le hp hL.1
  have hk : ((max 0 K.lower : ℤ) : ℝ) / ((G : ℝ) * (S : ℝ)) ≤ f := by
    rw [(Int.cast_mono (R := ℝ)).map_max, ← max_div_div_right hgs.le, Int.cast_zero, zero_div]
    exact max_le hf (by simpa only [S, Int.cast_mul, Int.cast_natCast] using hK.1)
  have hfl : 0 ≤ ((max 0 K.lower : ℤ) : ℝ) / ((G : ℝ) * (S : ℝ)) :=
    div_nonneg (Int.cast_nonneg (le_max_left _ _)) hgs.le
  have hku : f ≤ (K.upper : ℝ) / ((G : ℝ) * (S : ℝ)) := by
    simpa only [S, Int.cast_mul, Int.cast_natCast] using hK.2
  have htwo : (0 : ℝ) ≤ 2 := by norm_num only
  have h₀ :=
    div_le_div₀ (mul_nonneg (mul_nonneg htwo hp) hf)
      (mul_le_mul (mul_le_mul_of_nonneg_left hl htwo) hk hfl (mul_nonneg htwo hp)) hs hs₁
  have h₁ :=
    div_le_div₀ (mul_nonneg (mul_nonneg htwo (hp.trans hL.2)) (hf.trans hku))
      (mul_le_mul (mul_le_mul_of_nonneg_left hL.2 htwo) hku hf (mul_nonneg htwo (hp.trans hL.2)))
      (div_pos hr' hG') hs₀
  rw [quarter_ratio_eq hG'.ne' hS'.ne' hr₁.ne'] at h₀
  rw [quarter_ratio_eq hG'.ne' hS'.ne' hr'.ne'] at h₁
  have h :=
    quarter_round_ratios (a := 2 * (max 0 L.lower) * (max 0 K.lower)) (b := 2 * L.upper * K.upper)
      hG (mul_pos (Int.natCast_pos.mpr (Nat.succ_pos r)) hS) (mul_pos (Int.natCast_pos.mpr hr) hS)
      (by simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using h₀)
      (by simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using h₁)
  rw [show 2 * (p / s) * f = (2 * p * f) / s by ring]
  exact h

/-- Enclose the weight of `m` with Mangoldt base `p` at the logarithm
scale. Zero bases and zero indices contribute exactly zero. For a prime
index the two logarithm arguments coincide, so the interval is reused. -/
public def quarterWeightTicks (p m : ℕ) : Analysis.IntegerInterval :=
  if p = 0 ∨ m = 0 then ⟨0, 0⟩
  else
    let G := quarterLogScale
    let r := quarterCheckedRoot (m * G.toNat ^ 2)
    let L := quarterLogTicks m
    quarterRoundedWeight (if p = m then L else quarterLogTicks p) (quarterKernelTicks G L) r

private theorem quarter_weight_ticks_log {p m : ℕ} (hp : p ≠ 0) (hm : m ≠ 0) :
    (quarterWeightTicks p m).Contains quarterLogScale
      (2 * (Real.log p / Real.sqrt m) * quarterStairTest (Real.log m)) := by
  have hG := quarter_log_scale_pos
  have hGn : 0 < quarterLogScale.toNat := by
    exact_mod_cast
      (show (0 : ℤ) < (quarterLogScale.toNat : ℤ) by
        rw [Int.toNat_of_nonneg hG.le]; exact hG)
  have hr := Nat.sqrt_pos.mpr (mul_pos (Nat.pos_of_ne_zero hm) (pow_pos hGn 2))
  have h := quarter_sqrt_ticks quarterLogScale.toNat m
  have hcast : (quarterLogScale.toNat : ℝ) = (quarterLogScale : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hG.le)
  rw [hcast] at h
  have hG' : (0 : ℝ) < quarterLogScale := Int.cast_pos.mpr hG
  have hs : (if p = m then quarterLogTicks m else quarterLogTicks p) = quarterLogTicks p := by
    split
    · rename_i he
      exact congrArg quarterLogTicks he.symm
    · rfl
  simp only [quarterWeightTicks, hp, hm, false_or, ite_false, quarter_checked_root_eq, hs]
  have hlog := Real.log_nonneg (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hp))
  exact
    quarter_round_weight_sound hG hr hlog (quarter_test_nonneg _) (quarter_log_ticks_sound hp)
      (quarter_kernel_ticks_sound hG (quarter_log_ticks_sound hm))
      ((div_le_iff₀ hG').mpr
        (by simpa only [mul_comm (Real.sqrt (m : ℝ)) (quarterLogScale : ℝ)] using h.1))
      ((le_div_iff₀ hG').mpr
        (by simpa only [mul_comm (Real.sqrt (m : ℝ)) (quarterLogScale : ℝ)] using h.2))

/-- A row from the certified sieve encloses the actual Mangoldt-weighted
staircase test at every index in the sieve's covered range. -/
public theorem quarter_weight_ticks_sound {a b m : ℕ} (ha : a ≤ m) (hb : m < b) (hu : m ≤ 1600000) :
    (quarterWeightTicks (AnalyticNumberTheory.JointChebyshev.extendedMangoldtBase a b m) m).Contains
      quarterLogScale (quarterStairWeight m) := by
  let p := AnalyticNumberTheory.JointChebyshev.extendedMangoldtBase a b m
  have hp := AnalyticNumberTheory.JointChebyshev.extended_mangoldt_weight ha hb hu
  change Real.log (p : ℝ) = ArithmeticFunction.vonMangoldt m at hp
  change (quarterWeightTicks p m).Contains quarterLogScale (quarterStairWeight m)
  rw [quarterStairWeight, ← hp]
  by_cases hz : p = 0 ∨ m = 0
  · rcases hz with h | h <;>
      simp only [quarterWeightTicks, h, true_or, or_true, ite_true, Nat.cast_zero, Real.log_zero,
        Real.sqrt_zero, div_zero, zero_div, mul_zero, zero_mul, Analysis.IntegerInterval.Contains,
        Int.cast_zero, le_refl, and_self]
  · exact quarter_weight_ticks_log (fun h ↦ hz (Or.inl h)) (fun h ↦ hz (Or.inr h))

private def quarterSumTicks (tick : ℕ → Analysis.IntegerInterval) (a : ℕ) :
    ℕ → Analysis.IntegerInterval
  | 0 => ⟨0, 0⟩
  | n + 1 => (quarterSumTicks tick a n).add (tick (a + n))

private theorem quarter_sum_ticks_sound (tick : ℕ → Analysis.IntegerInterval) (f : ℕ → ℝ) (a n : ℕ)
    (h : ∀ m ∈ Finset.Ico a (a + n), (tick m).Contains quarterLogScale (f m)) :
    (quarterSumTicks tick a n).Contains quarterLogScale (∑ m ∈ Finset.Ico a (a + n), f m) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, quarterSumTicks,
      Analysis.IntegerInterval.Contains, Int.cast_zero, zero_div, le_refl, and_self]
  | succ n
    ih =>
    have hsub (m : ℕ) (hm : m ∈ Finset.Ico a (a + n)) :=
      h m
        (Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2.trans (Nat.lt_succ_self _)⟩)
    have hlast := h (a + n) (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.lt_succ_self _⟩)
    rw [quarterSumTicks, Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right a n)]
    exact Analysis.IntegerInterval.add_contains (ih hsub) hlast

/-- Bisect the interval before the linear scan, keeping kernel reduction
depth proportional to the leaf width rather than to the entire block. -/
private def quarterSplitTicks (tick : ℕ → Analysis.IntegerInterval) :
    ℕ → ℕ → ℕ → Analysis.IntegerInterval
  | 0, a, n => quarterSumTicks tick a n
  | fuel + 1, a, n =>
    let k := n / 2
    (quarterSplitTicks tick fuel a k).add (quarterSplitTicks tick fuel (a + k) (n - k))

private theorem quarter_split_ticks_sound (tick : ℕ → Analysis.IntegerInterval) (f : ℕ → ℝ)
    (fuel a n : ℕ) (h : ∀ m ∈ Finset.Ico a (a + n), (tick m).Contains quarterLogScale (f m)) :
    (quarterSplitTicks tick fuel a n).Contains quarterLogScale
      (∑ m ∈ Finset.Ico a (a + n), f m) := by
  induction fuel generalizing a n with
  | zero => exact quarter_sum_ticks_sound tick f a n h
  | succ fuel ih =>
    let k := n / 2
    have hk : a + k ≤ a + n := Nat.add_le_add_left (Nat.div_le_self n 2) a
    have hend : a + k + (n - k) = a + n := by
      rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.div_le_self n 2)]
    have hl :=
      ih a k
        (fun m hm ↦
          h m (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2.trans_le hk⟩))
    have hr :=
      ih (a + k) (n - k)
        (fun m hm ↦
          h m
            (Finset.mem_Ico.mpr
              ⟨(Nat.le_add_right a k).trans (Finset.mem_Ico.mp hm).1,
                (Finset.mem_Ico.mp hm).2.trans_eq hend⟩))
    rw [quarterSplitTicks, ← Finset.sum_Ico_consecutive f (Nat.le_add_right a k) hk]
    have hu := Analysis.IntegerInterval.add_contains hl hr
    rw [hend] at hu
    exact hu

/-- Replay a contiguous sieve interval once. The predicate selects by base
prime, so it can select all weights or just the terms of a prime prefix. -/
public def quarterBlockTicks (keep : ℕ → Bool) (a b : ℕ) : Analysis.IntegerInterval :=
  let base := AnalyticNumberTheory.JointChebyshev.extendedMangoldtBase a b
  let n := b - a
  quarterSplitTicks
    (fun m ↦
      let p := base m
      if keep p then quarterWeightTicks p m else ⟨0, 0⟩)
    (n.log2 - 7) a n

private theorem quarter_zero_ticks :
    (⟨0, 0⟩ : Analysis.IntegerInterval).Contains quarterLogScale 0 := by
  simp only [Analysis.IntegerInterval.Contains, Int.cast_zero, zero_div, le_refl, and_self]

private theorem quarter_block_row {a b m : ℕ} (ha : a ≤ m) (hb : m < b) (hu : m ≤ 1600000)
    (keep : ℕ → Bool) :
    let p := AnalyticNumberTheory.JointChebyshev.extendedMangoldtBase a b m
    (if keep p then quarterWeightTicks p m else ⟨0, 0⟩).Contains quarterLogScale
      (if keep m.minFac then quarterStairWeight m else 0) := by
  dsimp only
  by_cases hm : IsPrimePow m
  · rw [quarter_mangoldt_base_eq ha hb hu hm]
    have hw := quarter_weight_ticks_sound ha hb hu
    rw [quarter_mangoldt_base_eq ha hb hu hm] at hw
    split
    · exact hw
    · exact quarter_zero_ticks
  · have hzero : quarterStairWeight m = 0 := by
      rw [quarterStairWeight, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hm, zero_div, mul_zero,
        zero_mul]
    rw [hzero, ite_self]
    split
    · rw [← hzero]
      exact quarter_weight_ticks_sound ha hb hu
    · exact quarter_zero_ticks

/-- The integer block endpoints enclose the real weighted sum over the
same subinterval, with the selection stated in terms of minimum factors. -/
public theorem quarter_block_ticks_sound {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 1600000)
    (keep : ℕ → Bool) :
    (quarterBlockTicks keep a b).Contains quarterLogScale
      (∑ m ∈ Finset.Ico a b, if keep m.minFac then quarterStairWeight m else 0) := by
  unfold quarterBlockTicks
  have h :=
    quarter_split_ticks_sound _ (fun m ↦ if keep m.minFac then quarterStairWeight m else 0)
      ((b - a).log2 - 7) a (b - a)
      (fun m hm ↦ by
        rw [Nat.add_sub_of_le hab] at hm
        obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hm
        exact quarter_block_row hl hu (hu.le.trans hb) keep)
  rw [Nat.add_sub_of_le hab] at h
  exact h

private theorem quarter_composite_base_lt {m : ℕ} (hm : m < 1202610) (hp : IsPrimePow m)
    (hc : ¬m.Prime) : m.minFac < 1100 := by
  have hs := Nat.minFac_sq_le_self hp.pos hc
  by_contra h
  exact
    (by decide : ¬1100 ^ 2 < 1202610)
      ((Nat.pow_le_pow_left (Nat.le_of_not_gt h) 2).trans_lt (hs.trans_lt hm))

private theorem quarter_crossing_row {a b m : ℕ} (ha : 1100 ≤ a) (hab : a ≤ b) (hm : m < 1202610) :
    (if m.minFac < b then quarterStairWeight m else 0) =
      (if m.minFac < a then quarterStairWeight m else 0) +
        (if a ≤ m ∧ m < b ∧ m.Prime then quarterStairWeight m else 0) := by
  by_cases hp : m.Prime
  · rw [hp.minFac_eq]
    by_cases hma : m < a
    · simp only [ite_eq_left (hma.trans_le hab), ite_eq_left hma, not_le_of_gt hma, false_and,
        ite_false, add_zero]
    · by_cases hmb : m < b
      · rw [ite_eq_left hmb, ite_eq_right hma, ite_eq_left ⟨Nat.le_of_not_gt hma, hmb, hp⟩,
          zero_add]
      · simp only [ite_eq_right hma, hmb, false_and, and_false, ite_false, add_zero]
  · by_cases hpow : IsPrimePow m
    · have hma := (quarter_composite_base_lt hm hpow hp).trans_le ha
      simp only [ite_eq_left (hma.trans_le hab), ite_eq_left hma, hp, and_false, ite_false,
        add_zero]
    · simp only [quarterStairWeight, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow, zero_div,
        mul_zero, zero_mul, ite_self, add_zero]

/-- After the cutoff reaches 1100, a prefix advances only through the
primes of the new interval. Every contributing composite already has
base below 1100, so the higher powers are included in the initial prefix. -/
public theorem quarter_prefix_advance {a b : ℕ} (ha : 1100 ≤ a) (hab : a ≤ b) (hb : b ≤ 1202610) :
    (∑ m ∈ Finset.range 1202610 with m.minFac < b, quarterStairWeight m) =
      (∑ m ∈ Finset.range 1202610 with m.minFac < a, quarterStairWeight m) +
        ∑ m ∈ Finset.Ico a b, if m.Prime then quarterStairWeight m else 0 := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have hrow :=
    Finset.sum_congr (s₁ := Finset.range 1202610) rfl
      (fun m hm ↦ quarter_crossing_row ha hab (Finset.mem_range.mp hm))
  rw [Finset.sum_add_distrib] at hrow
  rw [hrow]
  apply
    congrArg ((∑ m ∈ Finset.range 1202610, if m.minFac < a then quarterStairWeight m else 0) + ·)
  have hs :
    (Finset.range 1202610).filter (fun m ↦ a ≤ m ∧ m < b ∧ m.Prime) =
      (Finset.Ico a b).filter Nat.Prime := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact ⟨fun h ↦ ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩, fun h ↦ ⟨h.1.2.trans_le hb, h.1.1, h.1.2, h.2⟩⟩
  rw [← Finset.sum_filter, hs, Finset.sum_filter]

/-- In a crossing interval, the same block checker can select only prime
rows using `a ≤ base`. Its sum is exactly the increment in the cutoff prefix. -/
public theorem quarter_crossing_ticks_sound {a b : ℕ} (ha : 1100 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1202610) :
    (quarterBlockTicks (fun p ↦ decide (a ≤ p)) a b).Contains quarterLogScale
      (∑ m ∈ Finset.Ico a b, if m.Prime then quarterStairWeight m else 0) := by
  have h :=
    quarter_block_ticks_sound hab (hb.trans (by decide : 1202610 ≤ 1600000))
      (fun p ↦ decide (a ≤ p))
  suffices he :
    (∑ m ∈ Finset.Ico a b, if decide (a ≤ m.minFac) then quarterStairWeight m else 0) =
      ∑ m ∈ Finset.Ico a b, if m.Prime then quarterStairWeight m else 0
    from he ▸ h
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hm
  by_cases hp : m.Prime
  · simp only [decide_eq_true_eq, hp.minFac_eq, hlo, hp, ite_true]
  · by_cases hpow : IsPrimePow m
    · have he := (quarter_composite_base_lt (hhi.trans_le hb) hpow hp).trans_le ha
      simp only [decide_eq_true_eq, not_le_of_gt he, hp, ite_false]
    · simp only [quarterStairWeight, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow, zero_div,
        mul_zero, zero_mul, ite_self]

/-- Lower and upper mass bounds over one integer interval, expressed at
the common tick scale. Adjacent bands add without further rounding. -/
public structure QuarterMassBand (a b : ℕ) (lower upper : ℤ) : Prop where
  lower_le : (lower : ℝ) / quarterLogScale ≤ ∑ m ∈ Finset.Ico a b, quarterStairWeight m
  le_upper : ∑ m ∈ Finset.Ico a b, quarterStairWeight m ≤ (upper : ℝ) / quarterLogScale

/-- Compare the proposed endpoints with one unfiltered integer block.
Nonpositive lower bounds follow directly from nonnegativity of the weights. -/
public def quarterMassCheck (a b : ℕ) (lower upper : ℤ) : Bool :=
  let all := quarterBlockTicks (fun _ ↦ true) a b
  decide (all.upper ≤ upper) && (if lower ≤ 0 then true else decide (lower ≤ all.lower))

private theorem quarter_stair_weight_nonneg (m : ℕ) : 0 ≤ quarterStairWeight m :=
  mul_nonneg
    (mul_nonneg (by norm_num only)
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)))
    (quarter_test_nonneg _)

private theorem quarter_init_eq_total {a b : ℕ} (hb : b ≤ 109893) :
    (∑ m ∈ Finset.Ico a b, if m.minFac < 109893 then quarterStairWeight m else 0) =
      ∑ m ∈ Finset.Ico a b, quarterStairWeight m := by
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hp : IsPrimePow m
  · rw [ite_eq_left ((Nat.minFac_le hp.pos).trans_lt ((Finset.mem_Ico.mp hm).2.trans_le hb))]
  · simp only [quarterStairWeight, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp, zero_div,
      mul_zero, zero_mul, ite_self]

/-- A successful check certifies a scalar interval contribution. The proof
uses the same arithmetic and sieve correctness as the crossing checks. -/
public theorem quarter_mass_band_of_check {a b : ℕ} {lower upper : ℤ} (hab : a ≤ b)
    (hb : b ≤ 1202610) (hc : quarterMassCheck a b lower upper = true) :
    QuarterMassBand a b lower upper := by
  simp only [quarterMassCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hb' := hb.trans (by decide : 1202610 ≤ 1600000)
  have hg : (0 : ℝ) ≤ quarterLogScale := (Int.cast_pos.mpr quarter_log_scale_pos).le
  have hall := quarter_block_ticks_sound hab hb' (fun _ ↦ true)
  refine
    ⟨?_, by
      simpa only [ite_true] using
        (hall.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hc.1) hg))⟩
  have hc' := hc.2
  split at hc'
  · rename_i hzero
    have hlo := div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hzero) hg
    exact hlo.trans (Finset.sum_nonneg (fun m _ ↦ quarter_stair_weight_nonneg m))
  · exact
      (div_le_div_of_nonneg_right (Int.cast_le.mpr (of_decide_eq_true hc')) hg).trans
        (by simpa only [ite_true] using hall.1)

/-- Add certified contributions of adjacent intervals to assemble a prefix
and a mass bound through the end of the second interval. -/
public theorem quarter_mass_band_join {a b c : ℕ} {l₀ u₀ l₁ u₁ : ℤ} (ha : a ≤ b) (hb : b ≤ c)
    (h₀ : QuarterMassBand a b l₀ u₀) (h₁ : QuarterMassBand b c l₁ u₁) :
    QuarterMassBand a c (l₀ + l₁) (u₀ + u₁) := by
  constructor
  · rw [Int.cast_add, add_div, ← Finset.sum_Ico_consecutive _ ha hb]
    exact add_le_add h₀.lower_le h₁.lower_le
  · rw [Int.cast_add, add_div, ← Finset.sum_Ico_consecutive _ ha hb]
    exact add_le_add h₀.le_upper h₁.le_upper

/-- Reuse the sieve's sparse list of nontrivial prime powers for the
part of the initial prefix above its first crossing. -/
private def quarterExtraEntries : List (ℕ × ℕ) :=
  AnalyticNumberTheory.JointChebyshev.extendedPowerEntries.filter
    (fun r ↦ decide (109893 ≤ r.1 ∧ r.1 < 1202610))

private def quarterExtraTick (r : ℕ × ℕ) : ℤ :=
  (quarterWeightTicks r.2 r.1).lower

private theorem quarter_extra_row {r : ℕ × ℕ} (h : r ∈ quarterExtraEntries) :
    r.1 ∈ (Finset.Ico 109893 1202610).filter (fun m ↦ m.minFac < 109893) ∧
      (quarterExtraTick r : ℝ) / quarterLogScale ≤ quarterStairWeight r.1 := by
  obtain ⟨m, p⟩ := r
  have h' := List.mem_filter.mp h
  obtain ⟨_, hp, hprime, i, _, he⟩ :=
    AnalyticNumberTheory.JointChebyshev.mem_extended_powers.mp h'.1
  have hm : 109893 ≤ m ∧ m < 1202610 := of_decide_eq_true h'.2
  have hd : p ∣ m := he ▸ dvd_pow_self p (Nat.succ_ne_zero (i + 1))
  have hf : m.minFac < 109893 :=
    (Nat.minFac_le_of_dvd hprime.two_le hd).trans_lt (hp.trans (by decide : 1265 < 109893))
  have hwt : ArithmeticFunction.vonMangoldt m = Real.log p := by
    rw [← he, ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero (i + 1)),
      ArithmeticFunction.vonMangoldt_apply_prime hprime]
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hm, hf⟩, ?_⟩
  rw [quarterStairWeight, hwt]
  have hm₀ := Nat.ne_of_gt ((by decide : 0 < 109893).trans_le hm.1)
  exact (quarter_weight_ticks_log hprime.ne_zero hm₀).1

private theorem quarter_extra_sum (rows : List (ℕ × ℕ)) (hn : (rows.map Prod.fst).Nodup)
    (hw : ∀ r ∈ rows, (quarterExtraTick r : ℝ) / quarterLogScale ≤ quarterStairWeight r.1) :
    (((rows.map quarterExtraTick).sum : ℤ) : ℝ) / quarterLogScale ≤
      ∑ m ∈ (rows.map Prod.fst).toFinset, quarterStairWeight m := by
  induction rows with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.toFinset_nil, Finset.sum_empty, Int.cast_zero,
      zero_div, le_refl]
  | cons r rows ih =>
    have hn' := List.nodup_cons.mp hn
    have hh := ih hn'.2 (fun q hq ↦ hw q (List.mem_cons_of_mem _ hq))
    have hr := hw r (List.mem_cons_self)
    rw [List.map_cons, List.sum_cons, Int.cast_add, add_div, List.map_cons, List.toFinset_cons,
      Finset.sum_insert (fun h ↦ hn'.1 (List.mem_toFinset.mp h))]
    exact add_le_add hr hh

private theorem quarter_extra_check :
    (quarterExtraEntries.map Prod.fst).Nodup ∧
      (quarterExtraEntries.map quarterExtraTick).sum = 200922807481 := by
  decide +kernel

private theorem quarter_extra_lower :
    0.200922807481 ≤
      ∑ m ∈ Finset.Ico 109893 1202610, if m.minFac < 109893 then quarterStairWeight m else 0 := by
  have hsum :=
    quarter_extra_sum quarterExtraEntries quarter_extra_check.1
      (fun _ hr ↦ (quarter_extra_row hr).2)
  rw [quarter_extra_check.2] at hsum
  have hsub :
    (quarterExtraEntries.map Prod.fst).toFinset ⊆
      (Finset.Ico 109893 1202610).filter (fun m ↦ m.minFac < 109893) := by
    intro m hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact (quarter_extra_row hr).1
  rw [← Finset.sum_filter]
  have ht : ((200922807481 : ℤ) : ℝ) / quarterLogScale = 0.200922807481 := by
    norm_num only [quarterLogScale, AnalyticNumberTheory.JointChebyshev.scale, Int.cast_natCast,
      Int.cast_ofNat, Nat.cast_ofNat]
  rw [ht] at hsum
  exact
    hsum.trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ ↦ quarter_stair_weight_nonneg n))

/-- The initial prefix follows from a lower mass bound below the first
crossing. The 143 higher powers above that crossing contribute a certified
additional lower bound, with no enumeration of the intervening composites. -/
public theorem quarter_initial_from_small
    (h : 492.537470908892 ≤ ∑ m ∈ Finset.range 109893, quarterStairWeight m) :
    492.738393716373 ≤ ∑ m ∈ Finset.range 1202610 with m.minFac < 109893, quarterStairWeight m := by
  rw [Finset.sum_filter, Finset.range_eq_Ico, ←
    Finset.sum_Ico_consecutive _ (by decide : 0 ≤ 109893) (by decide : 109893 ≤ 1202610),
    quarter_init_eq_total (Nat.le_refl _), ← Finset.range_eq_Ico]
  linarith only [add_le_add h quarter_extra_lower]

end PseudoPrime.PrimeTestBounds.MillerRabin
