/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.NumberField.DedekindClassSeries
import PseudoPrime.AnalyticNumberTheory.NumberField.DedekindUnitWeight
import PseudoPrime.Analysis.LatticeQuadrature
import PseudoPrime.AnalyticNumberTheory.NumberField.DedekindZetaPrimeSeries
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! # Continuation and nonvanishing of the pole-removed Dedekind zeta function -/

namespace PseudoPrime.AnalyticNumberTheory.NumberField

/-- On the closed unit disk the 3–4–1 polynomial has nonnegative real part.
Completing the square gives the sign needed for each power in the logarithm. -/
private theorem disk_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  rw [sq, Complex.mul_re, ← sq, ← sq, ← Complex.sq_norm_sub_sq_re]
  nlinarith only [sq_nonneg (z.re + 1), pow_le_one₀ (norm_nonneg z) hz (n := 2)]

/-- Powers of a contraction stay in the disk by multiplicativity of the norm. -/
private theorem norm_pow_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) : ‖z ^ n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg z) hz

/-- Multiplication by a contraction keeps a weight inside the open unit disk,
so the logarithmic series converges for both shifted weights. -/
private theorem factor_norm_lt {a w : ℂ} (h : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) : ‖a * w‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans_lt h

/-- The logarithmic Taylor series gives a nonnegative weighted sum for three
Euler factors with common radius below one and successive shifts by a contraction.
This adapts the unit-circle argument of Mathlib's LSeries.Nonvanishing. -/
private theorem factor_log_nonneg {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤
      3 * (-Complex.log (1 - (a : ℂ))).re + 4 * (-Complex.log (1 - a * z)).re +
        (-Complex.log (1 - a * z ^ 2)).re := by
  have h : ‖(a : ℂ)‖ < 1 := (Complex.norm_of_nonneg ha).trans_lt ha'
  have H := fun {w : ℂ} (hw : ‖w‖ < 1) ↦ Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hw)
  rw [←
    (((H h).mul_left 3).add ((H (factor_norm_lt h hz)).mul_left 4) |>.add
        (H (factor_norm_lt h (norm_pow_le_one hz 2)))).tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  simp only [mul_pow, ← Complex.ofReal_pow, Complex.div_natCast_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, ← mul_div_assoc, ← add_div]
  rw [← pow_mul, pow_mul']
  apply div_nonneg _ (Nat.cast_nonneg n)
  linarith only [mul_nonneg (pow_nonneg ha n) (disk_nonneg (norm_pow_le_one hz n))]

/-- A local inverse Euler factor of weight strictly inside the disk is the
exponential of its negative logarithm, allowing the three factors to combine. -/
private theorem factor_exp {w : ℂ} (hw : ‖w‖ < 1) :
    (1 - w)⁻¹ = Complex.exp (-Complex.log (1 - w)) := by
  have hne : w ≠ 1 := fun h ↦ hw.ne (h ▸ norm_one)
  rw [Complex.exp_neg, Complex.exp_log (sub_ne_zero.mpr hne.symm)]

/-- Exponentiating the logarithmic bound gives the local product inequality
used in the finite partial products of the three zeta functions. -/
private theorem factor_bound {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 ≤ ‖(1 - (a : ℂ))⁻¹ ^ 3 * (1 - a * z)⁻¹ ^ 4 * (1 - a * z ^ 2)⁻¹‖ := by
  have h : ‖(a : ℂ)‖ < 1 := (Complex.norm_of_nonneg ha).trans_lt ha'
  rw [factor_exp h, factor_exp (factor_norm_lt h hz),
    factor_exp (factor_norm_lt h (norm_pow_le_one hz 2))]
  simp only [← Complex.exp_natCast_mul, Nat.cast_ofNat, ← Complex.exp_add, Complex.norm_exp,
    Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Real.one_le_exp_iff]
  exact factor_log_nonneg ha ha' hz

variable (K : Type) [Field K] [NumberField K]

/-- Each prime ideal contributes at least one in norm to the weighted product.
Split the norm power into a positive radius and a shift of norm at most one. -/
private theorem prime_bound (P : IntegralIdealPrime K) {t : ℝ} (ht : 1 < t) {q : ℂ}
    (hq : 0 ≤ q.re) :
    1 ≤
      ‖(1 - primeIdealZetaWeight K t P)⁻¹ ^ 3 * (1 - primeIdealZetaWeight K (t + q) P)⁻¹ ^ 4 *
          (1 - primeIdealZetaWeight K (t + (q + q)) P)⁻¹‖ := by
  have hn : 0 < P.val.absNorm :=
    Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨P.val, mem_nonZeroDivisors_iff_ne_zero.mpr P.property.ne_zero⟩
  have hn' : (P.val.absNorm : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have ha := norm_primeIdealZetaWeight_lt_one K (s := t) ht P
  rw [primeIdealZetaWeight, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re,
    Complex.ofReal_re] at ha
  have hz : ‖(P.val.absNorm : ℂ) ^ (-q)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn) (neg_nonpos.mpr hq)
  have h := factor_bound (Real.rpow_nonneg (Nat.cast_nonneg _) _) ha hz
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_neg, sq] at h
  simp only [primeIdealZetaWeight, neg_add, Complex.cpow_add _ _ hn']
  exact h

/-- The Euler products at three equally spaced points have weighted norm at least
one. Pass the prime-by-prime estimate to the limit over finite sets of prime ideals. -/
private theorem product_bound {t : ℝ} (ht : 1 < t) {q : ℂ} (hq : 0 ≤ q.re) :
    1 ≤
      ‖NumberField.dedekindZeta K t ^ 3 * NumberField.dedekindZeta K (t + q) ^ 4 *
          NumberField.dedekindZeta K (t + (q + q))‖ := by
  have H {w : ℂ} (hw : 0 ≤ w.re) : 1 < ((t : ℂ) + w).re := ht.trans_le (le_add_of_nonneg_right hw)
  have hp :=
    (((hasProd_dedekindZeta K (s := t) ht).pow 3).mul ((hasProd_dedekindZeta K (H hq)).pow 4)).mul
      (hasProd_dedekindZeta K (H (w := q + q) (add_nonneg hq hq)))
  apply ge_of_tendsto (Filter.Tendsto.norm hp)
  refine Filter.Eventually.of_forall fun S ↦ ?_
  rw [norm_prod]
  exact Finset.one_le_prod₀ fun P _ ↦ prime_bound K P ht hq

variable {g : ℂ → ℂ}

/-- Clear the pole factors in the product inequality at a positive displacement.
The remaining fourth power of a difference quotient has a finite limit at a zero. -/
private theorem shifted_bound
    (he : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) {q : ℂ} (hq : 0 ≤ q.re)
    {x : ℝ} (hx : 0 < x) :
    ‖((x : ℂ) + q) ^ 4 * (x + (q + q))‖ ≤
      ‖(x : ℂ) * g (1 + x) ^ 3 * (g (1 + q + x) / x) ^ 4 * g (1 + (q + q) + x)‖ := by
  have ht : 1 < 1 + x := lt_add_of_pos_right 1 hx
  have H {w : ℂ} (hw : 0 ≤ w.re) : 1 < (1 + (x : ℂ) + w).re :=
    ht.trans_le (le_add_of_nonneg_right hw)
  have hp := product_bound K ht hq
  rw [Complex.ofReal_add, Complex.ofReal_one] at hp
  have hx' := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [add_right_comm 1 q, add_right_comm 1 (q + q), he _ (show 1 < (1 + (x : ℂ)).re from ht),
    he _ (H hq), he _ (H (w := q + q) (add_nonneg hq hq)), add_sub_cancel_left,
    add_assoc 1 (x : ℂ) q, add_assoc 1 (x : ℂ) (q + q), add_sub_cancel_left, add_sub_cancel_left]
  refine le_trans (le_mul_of_one_le_right (norm_nonneg _) hp) ?_
  rw [← norm_mul, ← add_assoc 1 (x : ℂ) q, ← add_assoc 1 (x : ℂ) (q + q)]
  apply le_of_eq
  apply congrArg norm
  rw [div_pow, ← mul_div_assoc, ← mul_div_right_comm, eq_div_iff (pow_ne_zero 4 hx')]
  ring

/-- Approach zero through positive real displacements. The complex derivative
at a zero supplies the limit of the quotient in the shifted product. -/
private theorem quotient_limit (hg : Differentiable ℂ g) {s : ℂ} (hz : g s = 0) :
    Filter.Tendsto (fun x : ℝ ↦ g (s + x) / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv g s)) := by
  have hc : Filter.Tendsto Complex.ofReal (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
    refine
      tendsto_nhdsWithin_iff.mpr
        ⟨?_,
          (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun x hx ↦
            Complex.ofReal_ne_zero.mpr (ne_of_gt hx)⟩
    exact Complex.ofReal_zero ▸ (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa only [Function.comp_def, hz, sub_zero, smul_eq_mul, inv_mul_eq_div] using
    (hg s).hasDerivAt.tendsto_slope_zero.comp hc

/-- A zero at a nonzero shift in the closed right half-plane would force the
weighted product to tend to zero, contradicting the Euler product lower bound. -/
private theorem shift_ne_zero (hg : Differentiable ℂ g)
    (he : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) {q : ℂ} (hq : 0 ≤ q.re)
    (hn : q ≠ 0) : g (1 + q) ≠ 0 := by
  intro hz
  have hx : Filter.Tendsto Complex.ofReal (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Complex.ofReal_zero ▸ (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have H (s : ℂ) := (hg.continuous.tendsto (s + 0)).comp (hx.const_add s)
  have hl := (((hx.add_const q).pow 4).mul (hx.add_const (q + q))).norm
  have hr :=
    (((hx.mul ((H 1).pow 3)).mul ((quotient_limit hg hz).pow 4)).mul (H (1 + (q + q)))).norm
  have h :=
    le_of_tendsto_of_tendsto hl hr
      ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun _ h ↦ shifted_bound K he hq h)
  rw [zero_add, zero_add, zero_mul, zero_mul, zero_mul, norm_zero] at h
  exact
    (norm_pos_iff.mpr
          (mul_ne_zero (pow_ne_zero 4 hn)
            (by
              rw [← two_mul]
              exact mul_ne_zero two_ne_zero hn))).not_ge
      h

/-- At one every entire pole-removed continuation is nonzero. Compare its
right limit with the positive residue in the analytic class number formula
to avoid requiring a normalization hypothesis in the existence assumption. -/
public theorem continuation_one_ne_zero (hg : Differentiable ℂ g)
    (he : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) : g 1 ≠ 0 := by
  have ht : Filter.Tendsto Complex.ofReal (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    Complex.ofReal_one ▸ (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  have h :=
    tendsto_nhds_unique ((hg.continuous.tendsto 1).comp ht)
      ((NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr'
        (eventually_mem_nhdsWithin.mono fun x hx ↦ (he x hx).symm))
  exact h.trans_ne (Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero K))

/-- An entire continuation of the pole-removed zeta function
is nonzero for real part at least one. Apply the shifted product argument
away from one to extend a strip hypothesis to all positive real parts. -/
public theorem dedekindZeta_continuation_ne_zero (hg : Differentiable ℂ g)
    (he : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) {s : ℂ}
    (hs : 1 ≤ s.re) : g s ≠ 0 := by
  by_cases hn : s = 1
  · exact hn.symm ▸ continuation_one_ne_zero K hg he
  have hq : 0 ≤ (s - 1).re := sub_nonneg.mpr hs
  simpa only [add_sub_cancel] using shift_ne_zero K hg he hq (sub_ne_zero.mpr hn)

/-- For every number field the product of s minus one and its Dedekind zeta
series on the right half-plane extends to an entire function. Apply smooth
lattice quadrature in the mixed embedding, whose real dimension is the
field degree, then unfold unit orbits and continue the class sums by Mellin
transforms. This supplies the witness for the universal ERH comparison. -/
public theorem hasDedekindContinuation : HasDedekindContinuation := by
  classical
  apply continuation_of_lattice_sums
  intro K _ _ J f hd hf _
  let L := NumberField.mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)
  let μ : MeasureTheory.Measure (NumberField.mixedEmbedding.mixedSpace K) := MeasureTheory.volume
  have hμ : MeasureTheory.VAddInvariantMeasure L (NumberField.mixedEmbedding.mixedSpace K) μ :=
    inferInstanceAs (MeasureTheory.VAddInvariantMeasure L.toAddSubgroup _ μ)
  have hn : Module.finrank ℝ (NumberField.mixedEmbedding.mixedSpace K) ≠ 0 :=
    (NumberField.mixedEmbedding.finrank K).trans_ne Module.finrank_pos.ne'
  obtain ⟨c, hc⟩ := Analysis.lattice_sum_rapid L (μ := μ) hn hf hd
  refine ⟨c, fun r ↦ ?_⟩
  simpa only [NumberField.mixedEmbedding.finrank, Complex.real_smul, one_div, Complex.ofReal_inv,
    inv_mul_eq_div] using hc r

end PseudoPrime.AnalyticNumberTheory.NumberField
