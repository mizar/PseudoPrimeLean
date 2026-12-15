/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighZeroMass
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighKernelData
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # A pole of the doubled K186 phase kernel -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Gaussian rationals used to check the certificate before embedding it into the complex
numbers. -/
private abbrev GQ :=
  QuadraticAlgebra ℚ (-1) 0

/-- Embed a Gaussian rational in the complex numbers by sending the quadratic generator to
`I`. -/
private noncomputable def toComplexGQ : GQ →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift
    ⟨Complex.I, by
      simp only [Complex.I_mul_I, Algebra.smul_def, map_neg, map_one, map_zero, zero_mul, neg_mul,
        one_mul, add_zero]⟩

/-- The rational real and imaginary coordinates of the center of the root disk. -/
private def cGQ : GQ :=
  ⟨-109185194 / 100000000, -72061783 / 100000000⟩

/-- The coefficient of order `j` after translating the K186 input polynomial by `c`.
The binomial formula lets the kernel evaluate it in Gaussian rational arithmetic. -/
private def shiftedTick (c : GQ) (j : ℕ) : GQ :=
  ∑ m ∈ Finset.range 41,
    algebraMap ℚ GQ ((coefficientTicks .k186)[m]?.getD 0 * (m.choose j : ℤ) : ℚ) * c ^ (m - j)

/-- The sum of the absolute coordinates, which bounds the norm after complex embedding. -/
private def absUpper (v : GQ) : ℚ :=
  |v.re| + |v.im|

/-- The K186 integer coefficient polynomial in the ratio of the two shifted factors. -/
private noncomputable def tickPolynomial : Polynomial ℂ :=
  ∑ m ∈ Finset.range 41, Polynomial.monomial m (((coefficientTicks .k186)[m]?.getD 0 : ℤ) : ℂ)

/-- The translated coefficient over the complex numbers is the embedded rational calculation. -/
private theorem tickTaylorCoeff (c : GQ) (j : ℕ) :
    (tickPolynomial.taylor (toComplexGQ c)).coeff j = toComplexGQ (shiftedTick c j) := by
  rw [Polynomial.taylor_coeff]
  unfold tickPolynomial shiftedTick
  simp only [map_sum, Polynomial.hasseDeriv_monomial, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, map_mul, map_pow, AlgHom.commutes, Int.cast_natCast, map_intCast]
  apply Finset.sum_congr rfl
  intro m _
  push_cast
  ring

/-- The centered polynomial expansion used to transfer the certified bounds to complex
evaluations. -/
private theorem tickTaylorEval (c : GQ) (w : ℂ) :
    tickPolynomial.eval w =
      ∑ j ∈ Finset.range 41, toComplexGQ (shiftedTick c j) * (w - toComplexGQ c) ^ j := by
  have hd : tickPolynomial.natDegree < 41 := by
    apply (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := 40) ?_).trans_lt (Nat.lt_succ_self _)
    intro j hj
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [← Polynomial.taylor_eval_sub (toComplexGQ c) tickPolynomial w]
  have hd' : (tickPolynomial.taylor (toComplexGQ c)).natDegree < 41 := by
    rw [Polynomial.natDegree_taylor]
    exact hd
  simp only [Polynomial.eval, Polynomial.eval₂_eq_sum_range' (RingHom.id ℂ) hd', tickTaylorCoeff,
    RingHom.id_apply]

/-- The complex embedding preserves both rational coordinates. -/
private theorem complexParts (v : GQ) :
    (toComplexGQ v).re = (v.re : ℝ) ∧ (toComplexGQ v).im = (v.im : ℝ) := by
  have h (r : ℚ) : algebraMap ℚ ℂ r = ((r : ℝ) : ℂ) := by exact (Complex.ofReal_ratCast r).symm
  unfold toComplexGQ
  simp only [QuadraticAlgebra.lift_apply_apply, Algebra.smul_def, h, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero, and_self]

/-- Compute the reciprocal of a nonzero Gaussian rational using its conjugate and squared
norm. -/
private def reciprocalGQ (v : GQ) : GQ :=
  ⟨v.re / (v.re ^ 2 + v.im ^ 2), -v.im / (v.re ^ 2 + v.im ^ 2)⟩

/-- A coordinate lower bound for the value at the center of the reciprocal disk. -/
private theorem reflectedConstant :
    (60000000000000 : ℚ) ≤
      max |(shiftedTick (reciprocalGQ cGQ) 0).re| |(shiftedTick (reciprocalGQ cGQ) 0).im| := by
  decide +kernel

/-- An absolute upper bound for the nonconstant terms throughout the reciprocal disk. -/
private theorem reflectedTail :
    (∑ j ∈ Finset.range 40,
        absUpper (shiftedTick (reciprocalGQ cGQ) (j + 1)) * (1 / 1000000 : ℚ) ^ (j + 1)) ≤
      400000000 := by
  decide +kernel

/-- The K186 input polynomial has no root in the closed disk about the reciprocal center.
The constant term dominates the norm of the remaining Taylor terms. -/
private theorem tick_near_reciprocal {u : ℂ}
    (hu : ‖u - toComplexGQ (reciprocalGQ cGQ)‖ ≤ 1 / 1000000) : tickPolynomial.eval u ≠ 0 := by
  let c := reciprocalGQ cGQ
  let a := fun j ↦ toComplexGQ (shiftedTick c j)
  have hlarge : (60000000000000 : ℝ) ≤ ‖a 0‖ := by
    have h : (60000000000000 : ℝ) ≤ max |(a 0).re| |(a 0).im| := by
      rw [(complexParts _).1, (complexParts _).2]
      exact_mod_cast reflectedConstant
    exact h.trans (max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _))
  rw [tickTaylorEval c, Finset.sum_range_succ']
  simp only [pow_zero, mul_one]
  intro h
  have hEq : ‖a 0‖ = ‖∑ j ∈ Finset.range 40, a (j + 1) * (u - toComplexGQ c) ^ (j + 1)‖ := by
    rw [show a 0 = -(∑ j ∈ Finset.range 40, a (j + 1) * (u - toComplexGQ c) ^ (j + 1)) from
        eq_neg_of_add_eq_zero_right h,
      norm_neg]
  have hupper : ‖∑ j ∈ Finset.range 40, a (j + 1) * (u - toComplexGQ c) ^ (j + 1)‖ ≤ 400000000 := by
    calc
      _ ≤ ∑ j ∈ Finset.range 40, absUpper (shiftedTick c (j + 1)) * (1 / 1000000 : ℝ) ^ (j + 1) :=
        by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_mul, norm_pow]
        have ha := Complex.norm_le_abs_re_add_abs_im (a (j + 1))
        rw [(complexParts _).1, (complexParts _).2, ← Rat.cast_abs, ← Rat.cast_abs, ←
          Rat.cast_add] at ha
        exact
          mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) hu _) (pow_nonneg (norm_nonneg _) _)
            ((norm_nonneg _).trans ha)
      _ ≤ _ := by
        have hr := (Rat.cast_le (K := ℝ)).mpr reflectedTail
        push_cast at hr
        exact hr
  linarith only [hlarge, hEq, hupper]

/-- The residual at the root disk center is bounded by the sum of its absolute coordinates. -/
private theorem trial_constant : absUpper (shiftedTick cGQ 0) ≤ 65000000 := by decide +kernel

/-- The linear coefficient has at least one coordinate of the specified size. -/
private theorem trial_linear :
    (9600000000000000 : ℚ) ≤ max |(shiftedTick cGQ 1).re| |(shiftedTick cGQ 1).im| := by
  decide +kernel

/-- The higher Taylor terms bound the derivative variation throughout the root disk. -/
private theorem trial_derivative :
    (∑ j ∈ Finset.range 39,
        (j + 2 : ℕ) * absUpper (shiftedTick cGQ (j + 2)) * (1 / 1000000 : ℚ) ^ (j + 1)) ≤
      960000000000 := by
  decide +kernel

/-- A derivative uniformly close to a nonzero slope on a closed disk, and a
small residual at its center, certify a zero in the disk. Apply the contraction
principle to the Newton map with the slope held fixed. -/
private theorem exists_zero_of_deriv_close {f f' : ℂ → ℂ} {c b : ℂ} {r : ℝ} {k : NNReal}
    (hr : 0 ≤ r) (hb : b ≠ 0) (hk : k < 1) (hd : ∀ z ∈ Metric.closedBall c r, HasDerivAt f (f' z) z)
    (hclose : ∀ z ∈ Metric.closedBall c r, ‖f' z - b‖ ≤ (k : ℝ) * ‖b‖)
    (hsmall : ‖f c‖ ≤ (1 - (k : ℝ)) * r * ‖b‖) : ∃ z ∈ Metric.closedBall c r, f z = 0 := by
  let T := fun z : ℂ ↦ z - f z / b
  let B := Metric.closedBall c r
  have hnorm : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hcenter : c ∈ B := Metric.mem_closedBall_self hr
  have hl : LipschitzOnWith k T B := by
    apply
      (convex_closedBall c r).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := fun z ↦
        1 - f' z / b)
    · intro z hz
      exact ((hasDerivAt_id z).sub ((hd z hz).div_const b)).hasDerivWithinAt
    · intro z hz
      change ‖1 - f' z / b‖ ≤ (k : ℝ)
      rw [show 1 - f' z / b = (b - f' z) / b by rw [sub_div, div_self hb], norm_div, norm_sub_rev]
      exact (div_le_iff₀ hnorm).mpr (hclose z hz)
  have hmap : Set.MapsTo T B B := by
    intro z hz
    have ht := hl.dist_le_mul z hz c hcenter
    have hc : dist (T c) c ≤ (1 - (k : ℝ)) * r := by
      rw [dist_eq_norm]
      change ‖c - f c / b - c‖ ≤ _
      rw [show c - f c / b - c = -(f c / b) by ring, norm_neg, norm_div]
      exact (div_le_iff₀ hnorm).mpr hsmall
    have hzr := Metric.mem_closedBall.mp hz
    exact
      Metric.mem_closedBall.mpr
        ((dist_triangle _ (T c) _).trans
          ((add_le_add (ht.trans (mul_le_mul_of_nonneg_left hzr k.coe_nonneg)) hc).trans_eq
            (by ring)))
  have hcont : ContractingWith k (hmap.restrict T B B) := by
    refine ⟨hk, ?_⟩
    intro x y
    exact hl x.property y.property
  obtain ⟨z, hz, he, _, _⟩ :=
    hcont.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmap hcenter (edist_ne_top _ _)
  have hz' : z - f z / b = z := he
  have hh : f z / b = 0 := by linear_combination -hz'
  exact ⟨z, hz, (div_eq_zero_iff.mp hh).resolve_right hb⟩

/-- The certified residual and derivative variation give a root in the closed K186 disk. -/
private theorem k186TickRoot :
    ∃ w ∈ Metric.closedBall (toComplexGQ cGQ) (1 / 1000000),
      tickPolynomial.eval w = 0 ∧ tickPolynomial.derivative.eval w ≠ 0 := by
  let c := toComplexGQ cGQ
  let a := fun j ↦ toComplexGQ (shiftedTick cGQ j)
  let r : ℝ := 1 / 1000000
  let f := fun w : ℂ ↦ ∑ j ∈ Finset.range 41, a j * (w - c) ^ j
  let d := fun w : ℂ ↦ ∑ j ∈ Finset.range 41, a j * ((j : ℂ) * (w - c) ^ (j - 1))
  have hal (j : ℕ) : ‖a j‖ ≤ (absUpper (shiftedTick cGQ j) : ℝ) := by
    have h := Complex.norm_le_abs_re_add_abs_im (a j)
    rwa [(complexParts _).1, (complexParts _).2, ← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_add] at
      h
  have hb : (9600000000000000 : ℝ) ≤ ‖a 1‖ := by
    have h : (9600000000000000 : ℝ) ≤ max |(a 1).re| |(a 1).im| := by
      rw [(complexParts _).1, (complexParts _).2]
      exact_mod_cast trial_linear
    exact h.trans (max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _))
  have fc : f c = a 0 := by
    unfold f
    rw [Finset.sum_range_succ']
    simp only [sub_self, pow_zero, mul_one, zero_pow (Nat.succ_ne_zero _), mul_zero,
      Finset.sum_const_zero, zero_add]
  have hd (w : ℂ) : HasDerivAt f (d w) w := by
    apply HasDerivAt.fun_sum
    intro j _
    simpa only [mul_one, Pi.pow_apply, id_eq] using
      ((((hasDerivAt_id w).sub_const c).pow j).const_mul (a j))
  have dd (w : ℂ) :
    d w - a 1 = ∑ j ∈ Finset.range 39, a (j + 2) * (((j + 2 : ℕ) : ℂ) * (w - c) ^ (j + 1)) := by
    unfold d
    rw [show 41 = 40 + 1 by rfl, Finset.sum_range_succ', show 40 = 39 + 1 by rfl,
      Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, Nat.zero_add, Nat.cast_one, Nat.sub_self,
      pow_zero, mul_one, add_zero, add_sub_cancel_right]
    rfl
  have hclose (w : ℂ) (hw : w ∈ Metric.closedBall c r) :
    ‖d w - a 1‖ ≤ ((1 / 10000 : NNReal) : ℝ) * ‖a 1‖ := by
    have hw' : ‖w - c‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
    rw [dd]
    let bound := fun j : ℕ ↦ (absUpper (shiftedTick cGQ (j + 2)) : ℝ) * ((j + 2 : ℕ) * r ^ (j + 1))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := bound) fun j _ ↦ ?_).trans ?_)
    · rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      exact
        mul_le_mul (hal _)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw' _) (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg _) _))
          ((norm_nonneg _).trans (hal _))
    · have hsum :
        (∑ j ∈ Finset.range 39,
            (j + 2 : ℕ) * (absUpper (shiftedTick cGQ (j + 2)) : ℝ) * r ^ (j + 1)) ≤
          960000000000 := by
        dsimp only [r]
        have h := (Rat.cast_le (K := ℝ)).mpr trial_derivative
        push_cast at h
        simpa only [Nat.cast_add, Nat.cast_ofNat] using h
      calc
        _ =
            ∑ j ∈ Finset.range 39,
              (j + 2 : ℕ) * (absUpper (shiftedTick cGQ (j + 2)) : ℝ) * r ^ (j + 1) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 960000000000 := hsum
        _ = ((1 / 10000 : NNReal) : ℝ) * (9600000000000000 : ℝ) := by
          norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (NNReal.coe_nonneg _)
  have hsmall : ‖f c‖ ≤ (1 - ((1 / 10000 : NNReal) : ℝ)) * r * ‖a 1‖ := by
    rw [fc]
    have h0 : ‖a 0‖ ≤ 65000000 := (hal _).trans (by exact_mod_cast trial_constant)
    have hbudget : (65000000 : ℝ) ≤ (1 - ((1 / 10000 : NNReal) : ℝ)) * r * 9600000000000000 := by
      norm_num only [r, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    refine h0.trans (hbudget.trans (mul_le_mul_of_nonneg_left hb ?_))
    norm_num only [r, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  obtain ⟨w, hw, hz⟩ :=
    exists_zero_of_deriv_close (b := a 1) (k := 1 / 10000) (by norm_num only [r])
      (by
        intro e; rw [e, norm_zero] at hb; norm_num only at hb)
      (by norm_num only) (fun w _ ↦ hd w) hclose hsmall
  have hd' : HasDerivAt (fun v ↦ tickPolynomial.eval v) (d w) w := by
    have he : f = (fun v ↦ tickPolynomial.eval v) := funext fun v ↦ (tickTaylorEval cGQ v).symm
    exact he ▸ hd w
  refine ⟨w, hw, (tickTaylorEval cGQ w).trans hz, ?_⟩
  rw [(tickPolynomial.hasDerivAt w).unique hd']
  intro he
  have h := hclose w hw
  rw [he, zero_sub, norm_neg] at h
  have hcoef : (((1 / 10000 : NNReal) : ℝ)) = 1 / 10000 := by
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [hcoef] at h
  linarith only [h, hb]

/-- A nonzero power u in the scale cancels the denominator of the
corresponding monomial. Keeping the coefficients abstract avoids unfolding
the tick table when factoring the reflected numerator. -/
private theorem tick_scale_cancel {u : ℂ} (hu : u ≠ 0) (a d x p : ℂ) :
    a / d * x * p = x * u / d * (a * (p / u)) := by
  rw [mul_comm x u, mul_div_assoc, mul_assoc u, mul_left_comm u, mul_left_comm u,
    mul_div_cancel₀ _ hu]
  ring

/-- In the nonzero shifted coordinate, factor the compact numerator into its leading power
and the integer coefficient polynomial evaluated at the ratio of the shifted factors. -/
private theorem tick_eval_factor {x : ℂ} (hx : x ≠ 0) :
    KernelId.k186.polynomial.eval₂ (Rat.castHom ℂ) x =
      (x ^ 40 / (((coefficientTicks .k186).sum : ℤ) : ℂ)) *
        tickPolynomial.eval ((x - 2 * (11 / 4 : ℂ)) / x) := by
  unfold KernelId.polynomial tickPolynomial
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_sub, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, map_div₀, map_intCast, map_mul, map_ofNat, KernelId.pole,
    KernelId.degree, Polynomial.eval₂_ofNat, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hsub : 40 - j + j = 40 := Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hp : x ^ 40 = x ^ (40 - j) * x ^ j := by rw [← pow_add, hsub]
  rw [div_pow, hp]
  exact tick_scale_cancel (pow_ne_zero j hx) _ _ _ _

/-- Move from the ratio coordinate back to the reflected argument of the phase kernel. -/
private noncomputable def poleCoordinate (w : ℂ) : ℂ :=
  11 / 4 + (11 / 2) / (w - 1)

/-- The root disk avoids the coordinate singularity and maps inside the certified pole rectangle. -/
private theorem poleCoordinateBounds (w : ℂ) (hw : ‖w - toComplexGQ cGQ‖ ≤ 1 / 1000000) :
    w ≠ 1 ∧
      399 / 1000 < (poleCoordinate w).re ∧
      (poleCoordinate w).re < 401 / 1000 ∧
      809 / 1000 < (poleCoordinate w).im ∧ (poleCoordinate w).im < 811 / 1000 := by
  let c := toComplexGQ cGQ
  have hc : c.re = (-109185194 / 100000000 : ℝ) := by
    rw [(complexParts cGQ).1]
    norm_num only [cGQ, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
  have hi : c.im = (-72061783 / 100000000 : ℝ) := by
    rw [(complexParts cGQ).2]
    norm_num only [cGQ, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
  have hwRe := (Complex.abs_re_le_norm (w - c)).trans hw
  rw [Complex.sub_re] at hwRe
  have hwRe' := (abs_le.mp hwRe).2
  have hwl : 2 < ‖w - 1‖ := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (w - 1))).1
    rw [Complex.sub_re, Complex.one_re] at h
    linarith only [hc, hwRe', h]
  have hcl : 2 < ‖c - 1‖ := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (c - 1))).1
    rw [Complex.sub_re, Complex.one_re] at h
    linarith only [hc, h]
  have hw' : w - 1 ≠ 0 := by
    intro e
    rw [e, norm_zero] at hwl
    norm_num only at hwl
  have hc' : c - 1 ≠ 0 := by
    intro e
    rw [e, norm_zero] at hcl
    norm_num only at hcl
  have hδ : ‖poleCoordinate w - poleCoordinate c‖ ≤ 1 / 100000 := by
    have h :
      poleCoordinate w - poleCoordinate c = ((11 / 2 : ℂ) * (c - w)) / ((w - 1) * (c - 1)) := by
      unfold poleCoordinate
      rw [add_sub_add_left_eq_sub, div_sub_div _ _ hw' hc']
      congr 1
      ring
    rw [h, norm_div, norm_mul, norm_mul, norm_sub_rev c w]
    have hn : ‖(11 / 2 : ℂ)‖ = 11 / 2 := by rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
    rw [hn, div_le_iff₀ (mul_pos (by linarith only [hwl]) (by linarith only [hcl]))]
    have hprod : 4 ≤ ‖w - 1‖ * ‖c - 1‖ := by
      have hfour : (2 : ℝ) * 2 = 4 := by norm_num only
      simpa only [hfour] using mul_le_mul hwl.le hcl.le (by norm_num only) (norm_nonneg (w - 1))
    linarith only [hw, hprod]
  have hRe := abs_le.mp ((Complex.abs_re_le_norm _).trans hδ)
  rw [Complex.sub_re] at hRe
  have hIm := abs_le.mp ((Complex.abs_im_le_norm _).trans hδ)
  rw [Complex.sub_im] at hIm
  have he : poleCoordinate c = ((11 / 4 : ℝ) : ℂ) + ((11 / 2 : ℝ) : ℂ) * (c - 1)⁻¹ := by
    rw [Complex.ofReal_div, Complex.ofReal_div]
    simp only [poleCoordinate, Complex.ofReal_ofNat, div_eq_mul_inv]
  have hrlo : (3991 / 10000 : ℝ) < (poleCoordinate c).re := by
    simp only [he, Complex.add_re, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul,
      sub_zero, Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, hc, hi]
    norm_num only
  have hrhi : (poleCoordinate c).re < 4009 / 10000 := by
    simp only [he, Complex.add_re, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul,
      sub_zero, Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, hc, hi]
    norm_num only
  have hilo : (8091 / 10000 : ℝ) < (poleCoordinate c).im := by
    simp only [he, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul,
      add_zero, zero_add, Complex.inv_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero, hc, hi]
    norm_num only
  have hihi : (poleCoordinate c).im < 8109 / 10000 := by
    simp only [he, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul,
      add_zero, zero_add, Complex.inv_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero, hc, hi]
    norm_num only
  exact
    ⟨sub_ne_zero.mp hw', by linarith only [hRe.1, hrlo], by linarith only [hRe.2, hrhi], by
      linarith only [hIm.1, hilo], by linarith only [hIm.2, hihi]⟩

/-- At a ratio other than one, subtracting twice the pole location and
dividing by the reflected coordinate recovers the ratio. This identifies
the argument of the polynomial and its derivative at the reflected pole. -/
private theorem reflected_tick_ratio {w : ℂ} (hw : w - 1 ≠ 0) :
    (-(11 / 2) / (w - 1) - 2 * (11 / 4)) / (-(11 / 2) / (w - 1)) = w := by
  rw [div_eq_iff (div_ne_zero (by norm_num only) hw), ← mul_div_assoc w, eq_div_iff hw, sub_mul,
    div_mul_cancel₀ _ hw]
  ring

/-- A root in the ratio coordinate gives a zero of the reflected numerator after the change
of variable. -/
private theorem tickReflection {w : ℂ} (hw : w ≠ 1) (hz : tickPolynomial.eval w = 0) :
    KernelId.k186.polynomial.eval₂ (Rat.castHom ℂ) (-poleCoordinate w + 11 / 4) = 0 := by
  have hw' : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  have h : -poleCoordinate w + 11 / 4 = -(11 / 2) / (w - 1) := by
    unfold poleCoordinate
    ring
  have hx : -poleCoordinate w + 11 / 4 ≠ 0 := by
    rw [h]
    exact div_ne_zero (by norm_num only) hw'
  rw [tick_eval_factor hx]
  have he :
    ((-poleCoordinate w + 11 / 4) - 2 * (11 / 4 : ℂ)) / (-poleCoordinate w + 11 / 4) = w := by
    rw [h]
    exact reflected_tick_ratio hw'
  rw [he, hz, mul_zero]

/-- The rational reciprocal maps to the complex inverse. -/
private theorem reciprocalGQ_cast (v : GQ) : toComplexGQ (reciprocalGQ v) = (toComplexGQ v)⁻¹ := by
  apply Complex.ext
  · rw [(complexParts _).1, Complex.inv_re, Complex.normSq_apply, (complexParts _).1,
      (complexParts _).2]
    simp only [reciprocalGQ, Rat.cast_div, Rat.cast_add, Rat.cast_mul, pow_two]
  · rw [(complexParts _).2, Complex.inv_im, Complex.normSq_apply, (complexParts _).1,
      (complexParts _).2]
    simp only [reciprocalGQ, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_neg, pow_two]

/-- The root disk avoids zero, and its inverse lies in the closed reciprocal disk of the
same radius. -/
private theorem reciprocalNear {w : ℂ} (hw : ‖w - toComplexGQ cGQ‖ ≤ 1 / 1000000) :
    w ≠ 0 ∧ ‖w⁻¹ - toComplexGQ (reciprocalGQ cGQ)‖ ≤ 1 / 1000000 := by
  let c := toComplexGQ cGQ
  have hc : c.re = (-109185194 / 100000000 : ℝ) := by
    rw [(complexParts cGQ).1]
    norm_num only [cGQ, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
  have hwRe := (Complex.abs_re_le_norm (w - c)).trans hw
  rw [Complex.sub_re] at hwRe
  have hwl : 1 < ‖w‖ := by
    have h := (abs_le.mp (Complex.abs_re_le_norm w)).1
    linarith only [hc, (abs_le.mp hwRe).2, h]
  have hcl : 1 < ‖c‖ := by
    have h := (abs_le.mp (Complex.abs_re_le_norm c)).1
    linarith only [hc, h]
  have hw' : w ≠ 0 := norm_pos_iff.mp ((by norm_num only : (0 : ℝ) < 1).trans hwl)
  have hc' : c ≠ 0 := norm_pos_iff.mp ((by norm_num only : (0 : ℝ) < 1).trans hcl)
  refine ⟨hw', ?_⟩
  rw [reciprocalGQ_cast]
  change ‖w⁻¹ - c⁻¹‖ ≤ _
  have h : w⁻¹ - c⁻¹ = (c - w) / (w * c) := by
    rw [← one_div, ← one_div, div_sub_div _ _ hw' hc', one_mul, mul_one]
  rw [h, norm_div, norm_mul, norm_sub_rev c w]
  have hprod : 1 ≤ ‖w‖ * ‖c‖ := by
    simpa only [one_mul] using mul_le_mul hwl.le hcl.le (by norm_num only) (norm_nonneg w)
  apply (div_le_iff₀ (mul_pos (norm_pos_iff.mpr hw') (norm_pos_iff.mpr hc'))).mpr
  linarith only [hw, hprod]

/-- The opposite numerator is nonzero when the integer coefficient polynomial does not vanish
at the inverse of the reflected ratio coordinate. -/
private theorem tickOpposite {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) (hz : tickPolynomial.eval w⁻¹ ≠ 0) :
    KernelId.k186.polynomial.eval₂ (Rat.castHom ℂ) (poleCoordinate w + 11 / 4) ≠ 0 := by
  have h1' : w - 1 ≠ 0 := sub_ne_zero.mpr h1
  have he : poleCoordinate w + 11 / 4 = (11 / 2) * w / (w - 1) := by
    unfold poleCoordinate
    rw [eq_div_iff h1', add_mul, add_mul, div_mul_cancel₀ _ h1']
    ring
  have hx : poleCoordinate w + 11 / 4 ≠ 0 := by
    rw [he]
    exact div_ne_zero (mul_ne_zero (by norm_num only) h0) h1'
  rw [tick_eval_factor hx]
  have hf :
    ((poleCoordinate w + 11 / 4) - 2 * (11 / 4 : ℂ)) / (poleCoordinate w + 11 / 4) = w⁻¹ := by
    rw [he]
    rw [div_eq_iff (div_ne_zero (mul_ne_zero (by norm_num only) h0) h1'), ← mul_div_assoc w⁻¹,
      mul_comm _ w, inv_mul_cancel_left₀ h0, eq_div_iff h1', sub_mul, div_mul_cancel₀ _ h1']
    ring
  rw [hf]
  have hsum : ((((coefficientTicks .k186).sum : ℤ) : ℂ)) ≠ 0 := by
    rw [high_gaussian_tick_sum]
    norm_num only [Int.cast_ofNat]
  exact mul_ne_zero (div_ne_zero (pow_ne_zero _ hx) hsum) hz

/-- The reflected numerator has a simple zero at the point corresponding to the certified root.
The ratio map has nonzero derivative and the remaining factor does not vanish. -/
private theorem tick_reflected_simple {w : ℂ} (h1 : w ≠ 1) (hz : tickPolynomial.eval w = 0)
    (hd : tickPolynomial.derivative.eval w ≠ 0) :
    ∃ d : ℂ,
      d ≠ 0 ∧
        HasDerivAt (fun z : ℂ ↦ KernelId.k186.polynomial.eval₂ (Rat.castHom ℂ) (-z + 11 / 4)) d
          (poleCoordinate w) := by
  let z := poleCoordinate w
  let x := fun t : ℂ ↦ -t + 11 / 4
  let ratio := fun t : ℂ ↦ (x t - 2 * (11 / 4 : ℂ)) / x t
  let scale := fun t : ℂ ↦ x t ^ 40 / (((coefficientTicks .k186).sum : ℤ) : ℂ)
  have h1' : w - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hx' : x z = -(11 / 2) / (w - 1) := by
    unfold x z poleCoordinate
    ring
  have hx : x z ≠ 0 := by
    rw [hx']
    exact div_ne_zero (by norm_num only) h1'
  have hr : ratio z = w := by
    unfold ratio
    rw [hx']
    exact reflected_tick_ratio h1'
  have hxD : HasDerivAt x (-1) z := by
    simpa only [x, Pi.neg_apply, id_eq] using (hasDerivAt_id z).neg.add_const (11 / 4)
  have hratio : HasDerivAt ratio (-(11 / 2 : ℂ) / x z ^ 2) z := by
    have h := (hxD.sub_const (2 * (11 / 4 : ℂ))).div hxD hx
    convert h using 1
    ring
  have hs := (hxD.pow 40).div_const (((coefficientTicks .k186).sum : ℤ) : ℂ)
  have hP :
    HasDerivAt (fun t ↦ tickPolynomial.eval (ratio t))
      (tickPolynomial.derivative.eval w * (-(11 / 2 : ℂ) / x z ^ 2)) z := by
    have h := (tickPolynomial.hasDerivAt (ratio z)).comp z hratio
    change HasDerivAt (fun t ↦ tickPolynomial.eval (ratio t)) _ z at h
    rwa [hr] at h
  have hsum : (((coefficientTicks .k186).sum : ℤ) : ℂ) ≠ 0 := by
    rw [high_gaussian_tick_sum]
    norm_num only [Int.cast_ofNat]
  have hs₀ : scale z ≠ 0 := div_ne_zero (pow_ne_zero _ hx) hsum
  let d := scale z * (tickPolynomial.derivative.eval w * (-(11 / 2 : ℂ) / x z ^ 2))
  refine
    ⟨d, mul_ne_zero hs₀ (mul_ne_zero hd (div_ne_zero (by norm_num only) (pow_ne_zero _ hx))), ?_⟩
  have hh : HasDerivAt (fun t ↦ scale t * tickPolynomial.eval (ratio t)) d z := by
    have h := hs.mul hP
    change HasDerivAt (fun t ↦ scale t * tickPolynomial.eval (ratio t)) _ z at h
    simpa only [scale, d, hr, hz, Pi.pow_apply, mul_zero, zero_add] using h
  apply hh.congr_of_eventuallyEq
  filter_upwards [(hxD.continuousAt.eventually_ne hx)] with t ht
  exact tick_eval_factor ht

/-- A nonzero derivative of the denominator gives the normalized quotient limit. -/
private theorem simpleQuotientLimit {f g : ℂ → ℂ} {z d : ℂ} (hf : ContinuousAt f z)
    (hg : HasDerivAt g d z) (hz : g z = 0) (hd : d ≠ 0) :
    Filter.Tendsto (fun w ↦ (w - z) * (f w / g w)) (nhdsWithin z ({z}ᶜ)) (nhds (f z / d)) := by
  have h : Filter.Tendsto (fun w ↦ g w / (w - z)) (nhdsWithin z ({z}ᶜ)) (nhds d) := by
    apply hg.tendsto_slope.congr'
    exact Filter.Eventually.of_forall fun w ↦ by rw [slope_def_field, hz, sub_zero]
  refine ((hf.tendsto.mono_left nhdsWithin_le_nhds).div h hd).congr' ?_
  exact
    Filter.Eventually.of_forall fun w ↦ by
      change f w / (g w / (w - z)) = (w - z) * (f w / g w)
      rw [div_div_eq_mul_div, mul_comm (f w) (w - z), mul_div_assoc]

/-- The reflected denominator with nonzero derivative gives a nonzero normalized limit. -/
private theorem secondKernel_simple_limit (K : KernelId) {z d : ℂ} (hplus : z + (K.pole : ℂ) ≠ 0)
    (hminus : -z + (K.pole : ℂ) ≠ 0)
    (hpos : K.polynomial.eval₂ (Rat.castHom ℂ) (z + (K.pole : ℂ)) ≠ 0)
    (hneg : K.polynomial.eval₂ (Rat.castHom ℂ) (-z + (K.pole : ℂ)) = 0) (hd : d ≠ 0)
    (hg : HasDerivAt (fun w : ℂ ↦ K.polynomial.eval₂ (Rat.castHom ℂ) (-w + (K.pole : ℂ))) d z) :
    ∃ R : ℂ,
      R ≠ 0 ∧
        Filter.Tendsto (fun w ↦ (w - z) * K.secondKernel w) (nhdsWithin z ({z}ᶜ)) (nhds R) := by
  let a : ℂ := K.pole
  let U := fun w : ℂ ↦ K.polynomial.eval₂ (Rat.castHom ℂ) (w + a)
  let V := fun w : ℂ ↦ K.polynomial.eval₂ (Rat.castHom ℂ) (-w + a)
  let F := fun w : ℂ ↦
    (K.normalization : ℂ) * Complex.exp (10 * w) * U w ^ 3 * (-w + a) ^ (K.degree + 2) /
      (w + a) ^ (3 * (K.degree + 2))
  have hU : ContinuousAt U z := by
    have h : Continuous (fun x ↦ (K.polynomial.map (Rat.castHom ℂ)).eval x) :=
      Polynomial.continuous _
    have hh : ContinuousAt (fun w : ℂ ↦ w + a) z := continuousAt_id.add continuousAt_const
    have h' := h.continuousAt.comp hh
    change ContinuousAt (fun w : ℂ ↦ (K.polynomial.map (Rat.castHom ℂ)).eval (w + a)) z at h'
    simpa only [U, Polynomial.eval_map] using h'
  have hP : ContinuousAt (fun w : ℂ ↦ w + a) z := continuousAt_id.add continuousAt_const
  have hM : ContinuousAt (fun w : ℂ ↦ -w + a) z := continuousAt_id.neg.add continuousAt_const
  have hE : ContinuousAt (fun w : ℂ ↦ Complex.exp (10 * w)) z :=
    Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)
  have hF : ContinuousAt F z :=
    (((continuousAt_const.mul hE).mul (hU.pow _)).mul (hM.pow _)).div (hP.pow _)
      (pow_ne_zero _ hplus)
  have hn : (K.normalization : ℂ) ≠ 0 := by exact_mod_cast (high_gaussian_normalization_pos K).ne'
  have hF₀ : F z ≠ 0 :=
    div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hn (Complex.exp_ne_zero _)) (pow_ne_zero _ hpos))
        (pow_ne_zero _ hminus))
      (pow_ne_zero _ hplus)
  have hQ := simpleQuotientLimit hF hg hneg hd
  have hSlope : Filter.Tendsto (fun w ↦ V w / (w - z)) (nhdsWithin z ({z}ᶜ)) (nhds d) := by
    apply hg.tendsto_slope.congr'
    exact Filter.Eventually.of_forall fun w ↦ by rw [slope_def_field, hneg, sub_zero]
  have hV : ∀ᶠ w in nhdsWithin z ({z}ᶜ), V w ≠ 0 :=
    (hSlope.eventually_ne hd).mono fun _ h ↦ fun e ↦ h (by rw [e, zero_div])
  refine ⟨F z / d, div_ne_zero hF₀ hd, hQ.congr' ?_⟩
  filter_upwards [hV, (hU.eventually_ne hpos).filter_mono nhdsWithin_le_nhds,
    (hP.eventually_ne hplus).filter_mono nhdsWithin_le_nhds,
    (hM.eventually_ne hminus).filter_mono nhdsWithin_le_nhds] with w hv hu hp hm
  rw [secondKernel_eq_reflect K hp hm hn hu hv]
  change (w - z) * (F w / V w) = _
  dsimp only [F, V]
  rw [div_div]

/-- At a point of the certified rectangle the normalized doubled K186 phase kernel tends to a
nonzero complex number. This is the simple pole coefficient needed when shifting a contour. -/
public theorem k186_secondKernel_simple_pole :
    ∃ z R : ℂ,
      z.re ∈ Set.Ioo (399 / 1000) (401 / 1000) ∧
        z.im ∈ Set.Ioo (809 / 1000) (811 / 1000) ∧
        R ≠ 0 ∧
        Filter.Tendsto (fun w ↦ (w - z) * KernelId.k186.secondKernel w) (nhdsWithin z ({z}ᶜ))
          (nhds R) := by
  obtain ⟨w, hw, hz, hd⟩ := k186TickRoot
  have hn : ‖w - toComplexGQ cGQ‖ ≤ 1 / 1000000 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
  obtain ⟨h1, hlo, hhi, hil, hih⟩ := poleCoordinateBounds w hn
  obtain ⟨h0, hinv⟩ := reciprocalNear hn
  obtain ⟨d, hd₀, hdd⟩ := tick_reflected_simple h1 hz hd
  let z := poleCoordinate w
  have hcast : ((KernelId.k186.pole : ℚ) : ℂ) = 11 / 4 := by
    norm_num only [KernelId.pole, Rat.cast_div, Rat.cast_ofNat]
  have hplus : z + (KernelId.k186.pole : ℂ) ≠ 0 := by
    intro e
    have h := congrArg Complex.re e
    rw [hcast, Complex.add_re, Complex.zero_re,
      show (11 / 4 : ℂ) = ((11 / 4 : ℝ) : ℂ) by
        rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofNat],
      Complex.ofReal_re] at h
    linarith only [h, hlo]
  have hminus : -z + (KernelId.k186.pole : ℂ) ≠ 0 := by
    intro e
    have h := congrArg Complex.re e
    rw [hcast, Complex.add_re, Complex.neg_re, Complex.zero_re,
      show (11 / 4 : ℂ) = ((11 / 4 : ℝ) : ℂ) by
        rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofNat],
      Complex.ofReal_re] at h
    linarith only [h, hhi]
  obtain ⟨R, hR, hlim⟩ :=
    secondKernel_simple_limit KernelId.k186 hplus hminus
      (by simpa only [hcast] using tickOpposite h0 h1 (tick_near_reciprocal hinv))
      (by simpa only [hcast] using tickReflection h1 hz) hd₀ (by simpa only [hcast] using hdd)
  exact ⟨z, R, ⟨hlo, hhi⟩, ⟨hil, hih⟩, hR, hlim⟩

/-- The doubled K186 phase kernel diverges in norm on a punctured
neighborhood of a point in the open right half of the critical strip.
A rational Taylor certificate isolates a denominator zero and bounds the opposite numerator. -/
public theorem k186_secondKernel_pole_in_rectangle :
    ∃ z : ℂ,
      z.re ∈ Set.Ioo (399 / 1000) (401 / 1000) ∧
        z.im ∈ Set.Ioo (809 / 1000) (811 / 1000) ∧
        Filter.Tendsto (fun w ↦ ‖KernelId.k186.secondKernel w‖) (nhdsWithin z ({z}ᶜ))
          Filter.atTop := by
  obtain ⟨w, hw, hz, _⟩ := k186TickRoot
  have hn : ‖w - toComplexGQ cGQ‖ ≤ 1 / 1000000 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
  obtain ⟨h1, hlo, hhi, hil, hih⟩ := poleCoordinateBounds w hn
  obtain ⟨h0, hinv⟩ := reciprocalNear hn
  exact
    ⟨poleCoordinate w, ⟨hlo, hhi⟩, ⟨hil, hih⟩,
      k186_secondKernel_norm_tendsto_atTop (by linarith only [hlo]) (by linarith only [hhi])
        (tickOpposite h0 h1 (tick_near_reciprocal hinv)) (tickReflection h1 hz)⟩

/-- In the open right half of the critical strip, the doubled K186 phase kernel diverges in
norm along a punctured neighborhood of a point certified by the rational rectangle. -/
public theorem k186_secondKernel_has_pole :
    ∃ z : ℂ,
      0 < z.re ∧
        z.re < 1 / 2 ∧
        Filter.Tendsto (fun w ↦ ‖KernelId.k186.secondKernel w‖) (nhdsWithin z ({z}ᶜ))
          Filter.atTop := by
  obtain ⟨z, hRe, _, hp⟩ := k186_secondKernel_pole_in_rectangle
  exact ⟨z, by linarith only [hRe.1], by linarith only [hRe.2], hp⟩

/-- Every real cap is exceeded inside the certified pole rectangle. Thus any contour estimate
requiring a uniform bound on this rectangle must avoid the pole or account for its contribution. -/
public theorem k186_secondKernel_unbounded_rectangle (B : ℝ) :
    ∃ w : ℂ,
      w.re ∈ Set.Ioo (399 / 1000) (401 / 1000) ∧
        w.im ∈ Set.Ioo (809 / 1000) (811 / 1000) ∧ B < ‖KernelId.k186.secondKernel w‖ := by
  obtain ⟨z, hzRe, hzIm, hp⟩ := k186_secondKernel_pole_in_rectangle
  have hre := Complex.continuous_re.continuousAt.eventually_mem (Ioo_mem_nhds hzRe.1 hzRe.2)
  have him := Complex.continuous_im.continuousAt.eventually_mem (Ioo_mem_nhds hzIm.1 hzIm.2)
  exact
    (((hre.and him).filter_mono nhdsWithin_le_nhds).and
          (hp.eventually (Filter.eventually_gt_atTop B))).exists.imp
      fun w h ↦ ⟨h.1.1, h.1.2, h.2⟩

/-- Mellin weighting at frequency `2 * log X` multiplies the normalized pole coefficient
by `X ^ (2 * z)`. Its norm therefore grows at least as `X ^ (399 / 500)` for `X ≥ 1`. -/
public theorem k186_secondKernel_weighted_pole :
    ∃ z R : ℂ,
      z.re ∈ Set.Ioo (399 / 1000) (401 / 1000) ∧
        z.im ∈ Set.Ioo (809 / 1000) (811 / 1000) ∧
        R ≠ 0 ∧
        ∀ X : ℝ,
          1 ≤ X →
            ‖R‖ * X ^ (399 / 500 : ℝ) ≤ ‖R * (X : ℂ) ^ (2 * z)‖ ∧
              Filter.Tendsto (fun w ↦ (w - z) * (KernelId.k186.secondKernel w * (X : ℂ) ^ (2 * w)))
                (nhdsWithin z ({z}ᶜ)) (nhds (R * (X : ℂ) ^ (2 * z))) := by
  obtain ⟨z, R, hRe, hIm, hR, hp⟩ := k186_secondKernel_simple_pole
  refine ⟨z, R, hRe, hIm, hR, ?_⟩
  intro X hX
  have hx : 0 < X := zero_lt_one.trans_le hX
  have htwo (w : ℂ) : (2 * w).re = 2 * w.re := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from (Complex.ofReal_ofNat 2).symm, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  constructor
  · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, htwo]
    exact
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith only [hRe.1]))
        (norm_nonneg R)
  · have hc : ContinuousAt (fun w : ℂ ↦ (X : ℂ) ^ (2 * w)) z := by
      have ht : ContinuousAt (fun w : ℂ ↦ 2 * w) z := continuousAt_const.mul continuousAt_id
      exact ht.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    simpa only [mul_assoc] using hp.mul (hc.tendsto.mono_left nhdsWithin_le_nhds)

end PseudoPrime.PrimeTestBounds.MillerRabin
