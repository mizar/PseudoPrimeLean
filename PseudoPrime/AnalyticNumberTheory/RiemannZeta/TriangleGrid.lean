/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincPhaseRational
public import PseudoPrime.Analysis.TriangleMidpoint
public import PseudoPrime.Analysis.LogTaylorBounds

/-! # Rational midpoint cells for triangular moments -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Rational upper bound for the squared density at a rational midpoint.
Both Fourier components are nonnegative, so the phase enclosure is one-sided. -/
private def trigUpper (v : ℚ) : ℚ :=
  let w := Analysis.rationalScaledPhase (10 ^ 20) v 24 12
  let e : ℚ := 2125763 / 10 ^ 20
  4 * ((v - w.2 + e) ^ 2 + (1 - w.1 + e) ^ 2) / v ^ 6

/-- The two midpoint values rounded up on the grid of denominator 10^8.
The first coordinate uses an integer square root and the second uses a
Taylor upper bound for the logarithm with binary exponent j. -/
private def node (v : ℚ) (j : ℕ) : ℕ × ℕ :=
  let n := Nat.sqrt (⌈trigUpper v * 10 ^ 16⌉.toNat) + 1
  (n, ⌈(n : ℚ) * Analysis.rationalLogUpper v j 20⌉.toNat)

/-- Convert a rational ceiling to a nonnegative integer upper bound. -/
private theorem ceil_nat_upper (v : ℚ) : (v : ℝ) ≤ (⌈v⌉.toNat : ℝ) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (Int.le_ceil v)
  rw [Rat.cast_intCast] at h
  exact h.trans (by exact_mod_cast Int.self_le_toNat (⌈v⌉))

/-- At each positive midpoint through 20, the rounded sine and cosine
enclosures bound the squared density without taking a real square root. -/
private theorem trig_upper_sound {v : ℚ} (hp : 0 < (v : ℝ)) (hu : (v : ℝ) ≤ 20) :
    (Analysis.triangleModulus v * (1 / (v : ℝ))) ^ 2 ≤ (trigUpper v : ℝ) := by
  obtain ⟨hc, hs⟩ :=
    scaledPhase_trig_bounds v
      (by
        rw [abs_of_pos hp]; linarith only [hu])
  let w := Analysis.rationalScaledPhase (10 ^ 20) v 24 12
  have ha : (v : ℝ) - Real.sin v ≤ v - (w.2 : ℝ) + 2125763 / 10 ^ 20 := by
    dsimp only [w]
    linarith only [(abs_le.mp hs).1]
  have hb : 1 - Real.cos v ≤ 1 - (w.1 : ℝ) + 2125763 / 10 ^ 20 := by
    dsimp only [w]
    linarith only [(abs_le.mp hc).1]
  have hm :=
    add_le_add (pow_le_pow_left₀ (sub_nonneg.mpr (Real.sin_lt hp).le) ha 2)
      (pow_le_pow_left₀ (sub_nonneg.mpr (Real.cos_le_one _)) hb 2)
  rw [mul_pow, Analysis.triangleModulus_sq hp, div_pow, div_mul_div_comm, one_pow, mul_one, ←
    pow_add]
  simp only [trigUpper, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_sub,
    Rat.cast_one, Rat.cast_ofNat]
  exact
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num only)) (pow_pos hp 6).le

/-- The first rounded coordinate bounds the density. Square the comparison
and use the strict upper bound supplied by the successor of the integer root. -/
private theorem node_first {v : ℚ} (j : ℕ) (hp : 0 < (v : ℝ)) (hu : (v : ℝ) ≤ 20) :
    Analysis.triangleModulus v * (1 / (v : ℝ)) ≤ ((node v j).1 : ℝ) / 10 ^ 8 := by
  let m := ⌈trigUpper v * 10 ^ 16⌉.toNat
  have hs : (m : ℝ) ≤ ((node v j).1 : ℝ) ^ 2 := by exact_mod_cast (Nat.lt_succ_sqrt' m).le
  have hc := ceil_nat_upper (trigUpper v * 10 ^ 16)
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] at hc
  apply le_of_sq_le_sq _ (div_nonneg (Nat.cast_nonneg _) (by norm_num only))
  apply (trig_upper_sound hp hu).trans
  rw [div_pow, le_div_iff₀ (by norm_num only : (0 : ℝ) < (10 ^ 8) ^ 2)]
  exact
    (show (trigUpper v : ℝ) * (10 ^ 8) ^ 2 = trigUpper v * (10 : ℝ) ^ 16 by ring).le.trans
      (hc.trans hs)

/-- The second rounded coordinate includes the nonnegative logarithm.
The binary displacement hypothesis is checked on every dyadic block. -/
private theorem node_second {v : ℚ} (j : ℕ) (hp : 1 ≤ (v : ℝ)) (hu : (v : ℝ) ≤ 20)
    (hx : |1 - v / 2 ^ j| < 1) :
    Analysis.triangleModulus v * (Real.log v / v) ≤ ((node v j).2 : ℝ) / 10 ^ 8 := by
  have ht := zero_lt_one.trans_le hp
  have he := (Analysis.rationalLogBounds_sound (Rat.cast_pos.mp ht) j 20 hx).2
  have hm :=
    mul_le_mul (node_first j ht hu) he (Real.log_nonneg hp)
      (div_nonneg (Nat.cast_nonneg _) (by norm_num only))
  have hc := ceil_nat_upper (((node v j).1 : ℚ) * Analysis.rationalLogUpper v j 20)
  rw [Rat.cast_mul, Rat.cast_natCast] at hc
  apply
    le_trans
      (le_of_eq
        (show
          Analysis.triangleModulus v * (Real.log v / v) =
            Analysis.triangleModulus v * (1 / (v : ℝ)) * Real.log v
          by ring))
  apply hm.trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hc (by norm_num only)

/-- Sum both rounded ordinates on a uniform rational grid. Each node is
shared between the two coordinates before adding to the prefix totals. -/
private def totals (a h : ℚ) (j : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | i + 1 =>
    let p := node (a + (i + 1 / 2 : ℚ) * h) j
    let s := totals a h j i
    (s.1 + p.1, s.2 + p.2)

/-- Check the two sums with the curvature charge based on the left endpoint.
The interval is contained in the dyadic shell ending at 2^j. -/
private def blockCheck (a h : ℚ) (j n : ℕ) (u v : ℚ) : Bool :=
  let s := totals a h j n
  decide
    (1 ≤ a ∧
      0 < h ∧
      a + n * h ≤ 20 ∧
      a + n * h ≤ 2 ^ j ∧
      h * s.1 / 10 ^ 8 + n * (30 * a⁻¹ ^ 3 * h ^ 3 / 24) ≤ u ∧
      h * s.2 / 10 ^ 8 + n * (114 * a⁻¹ ^ 3 * h ^ 3 / 24) ≤ v)

/-- For a cell with midpoint m, use the same lower endpoint a for
the curvature bounds throughout the block. -/
private theorem cell_bound {a x h : ℝ} {m : ℚ} (j : ℕ) (ha : 1 ≤ a) (hx : a ≤ x) (hh : 0 < h)
    (hu : x + h ≤ 20) (he : (m : ℝ) = (x + (x + h)) / 2) (hd : |1 - m / 2 ^ j| < 1) :
    (∫ t in x..x + h, Analysis.triangleModulus t * (1 / t)) ≤
        h * ((node m j).1 : ℝ) / 10 ^ 8 + 30 * a⁻¹ ^ 3 * h ^ 3 / 24 ∧
      (∫ t in x..x + h, Analysis.triangleModulus t * (Real.log t / t)) ≤
        h * ((node m j).2 : ℝ) / 10 ^ 8 + 114 * a⁻¹ ^ 3 * h ^ 3 / 24 := by
  have hm : 1 ≤ (m : ℝ) := by linarith only [he, ha, hx, hh]
  have hv : (m : ℝ) ≤ 20 := by linarith only [he, hu, hh]
  have hp := ha.trans hx
  have hs :=
    pow_le_pow_left₀ (inv_pos.mpr (zero_lt_one.trans_le hp)).le
      (inv_anti₀ (zero_lt_one.trans_le ha) hx) 3
  have hw := mul_le_mul_of_nonneg_right hs (pow_pos hh 3).le
  have h₁ := Analysis.triangle_midpoint hp hu (le_add_of_nonneg_right hh.le) zero_le_one (le_refl 0)
  have h₂ := Analysis.triangle_midpoint hp hu (le_add_of_nonneg_right hh.le) (le_refl 0) zero_le_one
  simp only [zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero, add_sub_cancel_left,
    ← he] at h₁ h₂
  constructor
  · have hn := node_first j (zero_lt_one.trans_le hm) hv
    linarith only [h₁, hw, mul_le_mul_of_nonneg_left hn hh.le]
  · have hn := node_second j hm hv hd
    linarith only [h₂, hw, mul_le_mul_of_nonneg_left hn hh.le]

/-- Bounds for the two ordinary integrals on a single compact interval.
Only endpoints and scalar bounds are needed to concatenate blocks. -/
@[expose]
def TriangleBlock (a b u v : ℝ) : Prop :=
  (∫ t in a..b, Analysis.triangleModulus t * (1 / t)) ≤ u ∧
    (∫ t in a..b, Analysis.triangleModulus t * (Real.log t / t)) ≤ v

/-- On intervals with positive endpoints, both integrands are continuous.
Add the two interval integrals separately at the common endpoint. -/
theorem triangle_block_add {a b c u v s r : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : TriangleBlock a b u v) (h₂ : TriangleBlock b c s r) :
    TriangleBlock a c (u + s) (v + r) := by
  have hi (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (fun t ↦ Analysis.triangleModulus t * (1 / t)) MeasureTheory.volume x y ∧
      IntervalIntegrable (fun t ↦ Analysis.triangleModulus t * (Real.log t / t))
        MeasureTheory.volume x y := by
    have hp (t : ℝ) (ht : t ∈ Set.uIcc x y) : 0 < t := (lt_min hx hy).trans_le ht.1
    have hn (t : ℝ) (ht : t ∈ Set.uIcc x y) : t ≠ 0 := (hp t ht).ne'
    have hk : ContinuousOn Analysis.triangleModulus (Set.uIcc x y) := fun t ht ↦
      (Analysis.triangleModulus_continuousAt (hp t ht)).continuousWithinAt
    exact
      ⟨(hk.mul (continuousOn_const.div continuousOn_id hn)).intervalIntegrable,
        (hk.mul ((continuousOn_id.log hn).div continuousOn_id hn)).intervalIntegrable⟩
  constructor
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi a b ha hb).1 (hi b c hb hc).1]
    exact add_le_add h₁.1 h₂.1
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi a b ha hb).2 (hi b c hb hc).2]
    exact add_le_add h₁.2 h₂.2

/-- The pair of integer totals certifies both integrals, with one
curvature charge per cell. Induct by adjoining the last cell. -/
private theorem totals_sound {a h : ℚ} (j n : ℕ) (ha : 1 ≤ (a : ℝ)) (hh : 0 < (h : ℝ))
    (hu : (a : ℝ) + n * h ≤ 20) (hd : (a : ℝ) + n * h ≤ 2 ^ j) :
    TriangleBlock a ((a : ℝ) + n * h)
      (h * ((totals a h j n).1 : ℝ) / 10 ^ 8 + n * (30 * (a : ℝ)⁻¹ ^ 3 * h ^ 3 / 24))
      (h * ((totals a h j n).2 : ℝ) / 10 ^ 8 + n * (114 * (a : ℝ)⁻¹ ^ 3 * h ^ 3 / 24)) := by
  induction n with
  | zero =>
    simp only [TriangleBlock, totals, Nat.cast_zero, zero_mul, add_zero, mul_zero, zero_div,
      intervalIntegral.integral_same, le_refl, and_self]
  | succ i ih =>
    let x := (a : ℝ) + i * h
    let m := a + (i + 1 / 2 : ℚ) * h
    have he : (m : ℝ) = (x + (x + h)) / 2 := by
      simp only [m, x, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_one,
        Rat.cast_ofNat]
      ring
    have hx : (a : ℝ) ≤ x := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hh.le)
    have hp := zero_lt_one.trans_le ha
    have hz : (a : ℝ) + (i.succ : ℝ) * h = x + h := by
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    rw [hz] at hu hd ⊢
    have hv : |1 - m / 2 ^ j| < 1 := by
      have hm : (0 : ℚ) < m := Rat.cast_pos.mp (by linarith only [hp, hx, he, hh] : (0 : ℝ) < m)
      have hw : m ≤ (2 : ℚ) ^ j := by
        apply (Rat.cast_le (K := ℝ)).mp
        rw [Rat.cast_pow, Rat.cast_ofNat]
        linarith only [hd, he, hh]
      have ht := pow_pos (by norm_num only : (0 : ℚ) < 2) j
      rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one ht).mpr hw))]
      exact sub_lt_self _ (div_pos hm ht)
    have hh₁ :=
      ih ((le_add_of_nonneg_right hh.le).trans hu) ((le_add_of_nonneg_right hh.le).trans hd)
    have hh₂ := cell_bound j ha hx hh hu he hv
    have ht :=
      triangle_block_add hp (hp.trans_le hx) ((hp.trans_le hx).trans (lt_add_of_pos_right x hh)) hh₁
        (show TriangleBlock x (x + h) _ _ from hh₂)
    simp only [TriangleBlock, totals, Nat.cast_add, Nat.cast_succ]
    dsimp only [TriangleBlock, m] at ht
    constructor
    · linarith only [ht.1]
    · linarith only [ht.2]

/-- A successful rational check supplies both real integral bounds.
Only this implication needs to relate the grid arithmetic to the analysis. -/
private theorem triangle_block_sound {a h u v : ℚ} {j n : ℕ} (hc : blockCheck a h j n u v = true) :
    TriangleBlock a ((a : ℝ) + n * h) u v := by
  unfold blockCheck at hc
  dsimp only at hc
  obtain ⟨ha, hh, hu, hd, hs, ht⟩ := of_decide_eq_true hc
  have hl := (Rat.cast_le (K := ℝ)).mpr ha
  have he := (Rat.cast_le (K := ℝ)).mpr hu
  have hf := (Rat.cast_le (K := ℝ)).mpr hd
  have hg := (Rat.cast_le (K := ℝ)).mpr hs
  have hk := (Rat.cast_le (K := ℝ)).mpr ht
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_natCast, Rat.cast_div,
    Rat.cast_ofNat, Rat.cast_one] at hl he hf hg hk
  have hm := totals_sound j n hl (Rat.cast_pos.mpr hh) he hf
  exact ⟨hm.1.trans hg, hm.2.trans hk⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
