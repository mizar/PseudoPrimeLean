/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStaircaseTest
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.ExtendedSieve
public import PseudoPrime.Analysis.IntegerIntervalComputed
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.PrimeTicks
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Nat.Sqrt

/-! # Scalar enclosures for the quarter staircase's prime-power weights -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The certified sieve's base agrees with the minimum prime factor at
every in-range prime power. Equality of their positive logarithms fixes
the base, allowing the same lookup to control both weight and prefix. -/
theorem quarter_mangoldt_base_eq {a b m : ℕ} (ha : a ≤ m) (hb : m < b) (hu : m ≤ 1600000)
    (hm : IsPrimePow m) :
    AnalyticNumberTheory.JointChebyshev.extendedMangoldtBase a b m = m.minFac := by
  have h := AnalyticNumberTheory.JointChebyshev.extended_mangoldt_weight ha hb hu
  have hpos := ArithmeticFunction.vonMangoldt_pos_iff.mpr hm
  have hbase : 0 < AnalyticNumberTheory.JointChebyshev.extendedMangoldtBase a b m := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.cast_zero, Real.log_zero] at h
    exact hpos.ne' h.symm
  rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hm] at h
  exact
    Nat.cast_injective
      (Real.log_injOn_pos (Nat.cast_pos.mpr hbase)
        (Nat.cast_pos.mpr (Nat.minFac_prime hm.ne_one).pos) h)

/-- The fourth Taylor polynomial of `log (1+z)` at zero. The
fixed-point logarithm lookup evaluates it on a short positive residual. -/
noncomputable def quarticLogResidual (z : ℝ) : ℝ :=
  z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4

private theorem quartic_log_deriv (z : ℝ) :
    HasDerivAt quarticLogResidual (1 - z + z ^ 2 - z ^ 3) z := by
  have h :=
    (((hasDerivAt_id z).sub ((hasDerivAt_id z).pow 2 |>.div_const 2)).add
          ((hasDerivAt_id z).pow 3 |>.div_const 3)).sub
      ((hasDerivAt_id z).pow 4 |>.div_const 4)
  convert h using 1
  · rfl
  · simp only [id_eq, mul_one]
    ring

private theorem quartic_log_deriv_error {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt (fun t ↦ Real.log (1 + t) - quarticLogResidual t) (z ^ 4 / (1 + z)) z := by
  have hn : 1 + z ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one hz).ne'
  have h := (Real.hasDerivAt_log hn).comp z ((hasDerivAt_id z).const_add 1)
  convert h.sub (quartic_log_deriv z) using 1
  · rfl
  · simp only [mul_one]
    rw [div_eq_iff hn, sub_mul, inv_mul_cancel₀ hn]
    ring

private theorem quartic_log_deriv_extra {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt (fun t ↦ quarticLogResidual t + t ^ 5 / 5 - Real.log (1 + t)) (z ^ 5 / (1 + z))
      z := by
  have hn : 1 + z ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one hz).ne'
  have h := (Real.hasDerivAt_log hn).comp z ((hasDerivAt_id z).const_add 1)
  convert ((quartic_log_deriv z).add ((hasDerivAt_id z).pow 5 |>.div_const 5)).sub h using 1
  · rfl
  · simp only [id_eq, mul_one]
    rw [div_eq_iff hn, sub_mul, inv_mul_cancel₀ hn]
    ring

/-- The nonnegative logarithmic residual lies between its fourth and
fifth Taylor polynomials. Both errors vanish at zero and have an
explicit nonnegative derivative on the half-line. -/
theorem quartic_log_residual_bounds {z : ℝ} (hz : 0 ≤ z) :
    quarticLogResidual z ≤ Real.log (1 + z) ∧
      Real.log (1 + z) ≤ quarticLogResidual z + z ^ 5 / 5 := by
  have hmono {f : ℝ → ℝ} {d : ℕ} (h : ∀ x, 0 ≤ x → HasDerivAt f (x ^ d / (1 + x)) x) :
    MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x hx ↦ (h x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (h x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦
        div_nonneg (pow_nonneg (interior_subset hx) _)
          (by
            have hx' : 0 ≤ x := interior_subset hx
            exact add_nonneg zero_le_one hx'))
  have hl :=
    hmono (fun _ ↦ quartic_log_deriv_error) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  have hu :=
    hmono (fun _ ↦ quartic_log_deriv_extra) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  norm_num only [quarticLogResidual, add_zero, zero_pow, zero_div, sub_zero, Real.log_one, zero_sub,
    sub_nonneg] at hl hu
  exact ⟨hl, hu⟩

/-- At a positive integer scale, the integer square root and its
successor enclose the scaled real square root. The scalar bounds are
used for both weights and prime-crossing radii. -/
theorem quarter_sqrt_ticks (G m : ℕ) :
    (Nat.sqrt (m * G ^ 2) : ℝ) ≤ (G : ℝ) * Real.sqrt m ∧
      (G : ℝ) * Real.sqrt m ≤ ((Nat.sqrt (m * G ^ 2) + 1 : ℕ) : ℝ) := by
  let n := m * G ^ 2
  have hn : Real.sqrt n = (G : ℝ) * Real.sqrt m := by
    dsimp only [n]
    rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg _), mul_comm]
  rw [← hn]
  have hlo : ((Nat.sqrt n : ℕ) : ℝ) ^ 2 ≤ n := by
    exact_mod_cast (Nat.le_sqrt'.mp (show Nat.sqrt n ≤ Nat.sqrt n from le_rfl))
  have hhi : (n : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast (Nat.lt_succ_sqrt' n).le
  exact ⟨Real.le_sqrt_of_sq_le hlo, Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, hhi⟩⟩

private def quarterNewton (n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r => quarterNewton n k (min r ((r + n / r) / 2))

/-- Compute a candidate integer square root with six Newton steps.
Two squarings validate the result. Fall back to the exact root if either check fails. -/
def quarterCheckedRoot (n : ℕ) : ℕ :=
  let r := quarterNewton n 6 (1 <<< (n.log2 / 2 + 1))
  if r ^ 2 ≤ n ∧ n < (r + 1) ^ 2 then r else n.sqrt

/-- The checked root agrees with `Nat.sqrt`, including at zero and at
perfect squares, so it can be used in the fixed-point square-root enclosure. -/
theorem quarter_checked_root_eq (n : ℕ) : quarterCheckedRoot n = n.sqrt := by
  unfold quarterCheckedRoot
  dsimp only
  split
  · rename_i h
    exact le_antisymm (Nat.le_sqrt'.mpr h.1) (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr h.2))
  · rfl

/-- Use the Chebyshev grid's common scale for all logarithm endpoints. -/
def quarterLogScale : ℤ :=
  AnalyticNumberTheory.JointChebyshev.scale

/-- The logarithm grid uses a positive scale, so integer ticks preserve order. -/
theorem quarter_log_scale_pos : 0 < quarterLogScale := by decide

private def quarterGridLog (i : ℕ) : Analysis.IntegerInterval :=
  let row := AnalyticNumberTheory.JointChebyshev.gridTicks i
  ⟨row.1, row.2⟩

private theorem quarter_grid_log_contains {i : ℕ} (hi : i < 33) :
    (quarterGridLog i).Contains quarterLogScale (Real.log ((32 + (i : ℝ)) / 32)) := by
  simpa only [quarterGridLog, quarterLogScale, Analysis.IntegerInterval.Contains,
    Int.cast_natCast] using AnalyticNumberTheory.JointChebyshev.gridTicks_sound hi

/-- Round the quartic correction for the residual `r/d`. Its four
monomials and denominator are nonnegative. Subtract in the integers
so the calculation is exact even when the numerator is negative. -/
private def quarticLogTick (r d : ℕ) : Analysis.IntegerInterval :=
  let a : ℕ := 12 * d ^ 3 + 4 * r ^ 2 * d
  let b : ℕ := 6 * r * d ^ 2 + 3 * r ^ 3
  Analysis.roundedConstant quarterLogScale (r * ((a : ℤ) - b)) (12 * d ^ 4 : ℕ)

/-- For the upper logarithm tick, round the error `r^5 / (5*d^5)`.
Only the final division requires signed rounding. -/
private def quinticLogErrorTick (r d : ℕ) : Analysis.IntegerInterval :=
  Analysis.roundedConstant quarterLogScale (r ^ 5 : ℕ) (5 * d ^ 5 : ℕ)

/-- Reordering the unsigned monomials leaves the quartic numerator
unchanged, so the same real error estimate still applies. -/
private theorem quartic_log_tick_eq (r d : ℕ) :
    quarticLogTick r d =
      Analysis.roundedConstant quarterLogScale
        ((r : ℤ) *
          (12 * (d : ℤ) ^ 3 - 6 * (r : ℤ) * (d : ℤ) ^ 2 + 4 * (r : ℤ) ^ 2 * d - 3 * (r : ℤ) ^ 3))
        (12 * (d : ℤ) ^ 4) := by
  simp only [quarticLogTick, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  congr 1
  ring

/-- Compute the logarithm enclosure at scale `10^12` using the
certified binary grid and the quartic residual. The interval endpoints
are rounded outwards using integer division. -/
def quarterLogTicks (p : ℕ) : Analysis.IntegerInterval :=
  let k := p.log2
  let q := 2 ^ k
  let j := 32 * p / q
  let r := 32 * p % q
  let d := j * q
  let base := ((quarterGridLog 32).scale k).add (quarterGridLog (j - 32))
  let P := base.add (quarticLogTick r d)
  ⟨P.lower, (P.add (quinticLogErrorTick r d)).upper⟩

private theorem quarter_residual_ticks {r d : ℕ} (hd : 0 < d) :
    (quarticLogTick r d).Contains quarterLogScale (quarticLogResidual ((r : ℝ) / d)) ∧
      (quinticLogErrorTick r d).Contains quarterLogScale (((r : ℝ) / d) ^ 5 / 5) := by
  have hd₀ : (0 : ℤ) < d := Int.natCast_pos.mpr hd
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hP :=
    Analysis.roundedConstant_contains (G := quarterLogScale) (by decide)
      (show 0 < 12 * (d : ℤ) ^ 4 from mul_pos (by norm_num only) (pow_pos hd₀ _)) (p :=
      (r : ℤ) *
        (12 * (d : ℤ) ^ 3 - 6 * (r : ℤ) * (d : ℤ) ^ 2 + 4 * (r : ℤ) ^ 2 * d - 3 * (r : ℤ) ^ 3))
  have hR :=
    Analysis.roundedConstant_contains (G := quarterLogScale) (by decide)
      (show 0 < 5 * (d : ℤ) ^ 5 from mul_pos (by norm_num only) (pow_pos hd₀ _)) (p := (r : ℤ) ^ 5)
  constructor
  · rw [quartic_log_tick_eq]
    convert hP using 1
    simp only [quarticLogResidual, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow,
      Int.cast_ofNat, Int.cast_natCast]
    have step (n : ℕ) (hn : n ≤ 4) :
      ((r : ℝ) / d) ^ n * (d : ℝ) ^ 4 = (r : ℝ) ^ n * (d : ℝ) ^ (4 - n) := by
      rw [div_pow, ← pow_sub_mul_pow (d : ℝ) hn, mul_comm (_ ^ (4 - n)), ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero n hdR.ne')]
    rw [eq_div_iff (mul_ne_zero (by norm_num only) (pow_ne_zero _ hdR.ne')),
      mul_comm (12 : ℝ) (_ ^ 4), ← mul_assoc]
    conv_lhs =>
      lhs
      rw [sub_mul, add_mul, sub_mul, div_mul_eq_mul_div _ 4, div_mul_eq_mul_div _ 3,
        div_mul_eq_mul_div _ 2, step 4 (by decide), step 3 (by decide), step 2 (by decide), ←
        pow_one ((r : ℝ) / d), step 1 (by decide)]
    ring
  · simp only [quinticLogErrorTick, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    convert hR using 1
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    rw [div_pow, div_div, mul_comm (_ ^ 5 : ℝ)]

/-- The outward integer logarithm ticks enclose the logarithm of every
positive natural input. The grid is shared with the Chebyshev sieve,
and the sharper residual is used for the staircase interpolation. -/
theorem quarter_log_ticks_sound {p : ℕ} (hp : p ≠ 0) :
    (quarterLogTicks p).Contains quarterLogScale (Real.log p) := by
  let k := p.log2
  let q := 2 ^ k
  let j := 32 * p / q
  let r := 32 * p % q
  let d := j * q
  let z := (r : ℝ) / d
  have ⟨hj, hj'⟩ := AnalyticNumberTheory.JointChebyshev.grid_range hp
  change 32 ≤ j at hj
  change j < 64 at hj'
  have hidx : j - 32 < 33 := (Nat.sub_lt_iff_lt_add hj).mpr (hj'.trans (by decide : 64 < 33 + 32))
  have hd : 0 < d := Nat.mul_pos ((by decide : 0 < 32).trans_le hj) (Nat.two_pow_pos _)
  have hz : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hp' : (p : ℝ) = 2 ^ k * ((32 + ((j - 32 : ℕ) : ℝ)) / 32) * (1 + z) :=
    AnalyticNumberTheory.JointChebyshev.binary_product hj hd rfl
      (by simpa only [d, j, r, Nat.mul_comm q j] using Nat.div_add_mod (32 * p) q)
  have hbase : 0 < (32 + ((j - 32 : ℕ) : ℝ)) / 32 :=
    div_pos (add_pos_of_pos_of_nonneg (by norm_num only) (Nat.cast_nonneg _)) (by norm_num only)
  have hone : 0 < 1 + z := add_pos_of_pos_of_nonneg zero_lt_one hz
  have h2 : (0 : ℝ) < 2 := by norm_num only
  have hlog :
    Real.log p = k * Real.log 2 + Real.log ((32 + ((j - 32 : ℕ) : ℝ)) / 32) + Real.log (1 + z) := by
    rw [hp', Real.log_mul (mul_pos (pow_pos h2 _) hbase).ne' hone.ne',
      Real.log_mul (pow_pos h2 _).ne' hbase.ne', Real.log_pow]
  have hln2 := quarter_grid_log_contains (by decide : 32 < 33)
  norm_num only [Nat.cast_ofNat] at hln2
  have hgrid :=
    Analysis.IntegerInterval.add_contains (Analysis.IntegerInterval.scale_contains (k := k) hln2)
      (quarter_grid_log_contains hidx)
  have ⟨hP, hR⟩ := quarter_residual_ticks (r := r) hd
  have hLo := Analysis.IntegerInterval.add_contains hgrid hP
  have hHi := Analysis.IntegerInterval.add_contains hLo hR
  have hres := quartic_log_residual_bounds hz
  rw [hlog]
  refine ⟨hLo.1.trans (add_le_add le_rfl hres.1), ?_⟩
  exact
    (add_le_add le_rfl hres.2).trans
      (by simpa only [quarterLogTicks, Int.cast_natCast, ← add_assoc, z, d, r, j, q, k] using hHi.2)

end PseudoPrime.PrimeTestBounds.MillerRabin
