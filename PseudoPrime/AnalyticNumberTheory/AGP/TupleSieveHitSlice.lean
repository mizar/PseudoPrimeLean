/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveHitLimit

/-! # Euler cancellation and unit slices for the Maynard prime-hit integral -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The one-dimensional Euler factor before removing retained primes.
Primes outside the allowed support or dividing the hit slope contribute
the inverse-harmonic local factor. -/
@[expose]
public noncomputable def maynardHitEulerFactor (P₀ P : Finset ℕ) (A : ℕ) : ℝ :=
  ∏ p ∈ P₀, if p ∈ P ∧ ¬p ∣ A then 1 else 1 - 1 / (p : ℝ)

/-- Removing a retained prime from the allowed support inserts exactly
the affine prime factor divided by that prime. -/
public theorem maynard_hit_euler_remove (P₀ P V : Finset ℕ) (A : ℕ) (hVP : V ⊆ P) (hP : P ⊆ P₀)
    (hp : ∀ p ∈ P₀, p.Prime) :
    maynardHitEulerFactor P₀ (P \ V) A =
      maynardHitEulerFactor P₀ P A * ∏ p ∈ V, (affinePrimeFactor A p : ℝ) / p := by
  let f (p : ℕ) : ℝ := if p ∈ P ∧ ¬p ∣ A then 1 else 1 - 1 / (p : ℝ)
  let g (p : ℕ) : ℝ := if p ∈ V then (affinePrimeFactor A p : ℝ) / p else 1
  have hpoint (p : ℕ) (h : p ∈ P₀) :
    (if p ∈ P \ V ∧ ¬p ∣ A then (1 : ℝ) else 1 - 1 / p) = f p * g p := by
    by_cases hv : p ∈ V
    · have hPp : p ∈ P := hVP hv
      have hs : ¬p ∈ P \ V := fun h ↦ (Finset.mem_sdiff.mp h).2 hv
      have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp p h).ne_zero
      rw [ite_eq_right (fun h ↦ hs h.1)]
      by_cases hd : p ∣ A
      · simp only [f, g, hPp, hd, hv, true_and, not_true_eq_false, ite_false, ite_true,
          affinePrimeFactor, div_self hpne, mul_one]
      · simp only [f, g, hPp, hd, hv, true_and, not_false_eq_true, ite_true, ite_false,
          affinePrimeFactor, Nat.cast_sub (hp p h).one_le, Nat.cast_one, one_mul]
        calc
          _ = (p : ℝ) / p - 1 / p := by rw [div_self hpne]
          _ = _ := by rw [sub_div]
    · have hm : p ∈ P \ V ↔ p ∈ P :=
        ⟨fun h ↦ (Finset.mem_sdiff.mp h).1, fun h ↦ Finset.mem_sdiff.mpr ⟨h, hv⟩⟩
      simp only [hm, f, g, ite_eq_right hv, mul_one]
  unfold maynardHitEulerFactor
  rw [Finset.prod_congr rfl hpoint, Finset.prod_mul_distrib]
  refine congrArg ((∏ p ∈ P₀, f p) * ·) ?_
  rw [← Finset.prod_subset (hVP.trans hP) (fun p _ hp ↦ ite_eq_right hp)]
  exact Finset.prod_congr rfl fun p hp ↦ ite_eq_left hp

/-- The local factors of the omitted Euler product cancel the slope
rescaling in the retained coefficient. The remaining denominator is
the original root-count denominator on the retained primes. -/
public theorem maynard_hit_retained_euler {ι : Type*} [Fintype ι] (A B : ι → ℕ) (m : ι)
    (P₀ P V : Finset ℕ) (hVP : V ⊆ P) (hP : P ⊆ P₀) (hp : ∀ p ∈ P₀, p.Prime) :
    (∏ p ∈ V,
          ((p : ℝ) / affinePrimeFactor (A m) p) /
            ((p : ℝ) - affineSieveRootCount Finset.univ A B p)) *
        maynardHitEulerFactor P₀ (P \ V) (A m) =
      maynardHitEulerFactor P₀ P (A m) *
        ∏ p ∈ V, 1 / ((p : ℝ) - affineSieveRootCount Finset.univ A B p) := by
  rw [maynard_hit_euler_remove P₀ P V (A m) hVP hP hp, mul_left_comm, ← Finset.prod_mul_distrib]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun p hpV ↦ ?_)
  let d : ℝ := (p : ℝ) - affineSieveRootCount Finset.univ A B p
  let φ : ℝ := affinePrimeFactor (A m) p
  have hprime := hp p (hP (hVP hpV))
  have hφ : φ ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (by
        rw [affinePrimeFactor]
        split
        · exact hprime.ne_zero
        · exact (Nat.sub_pos_of_lt hprime.one_lt).ne')
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  change ((p : ℝ) / φ / d) * (φ / p) = 1 / d
  rw [div_mul_eq_mul_div, div_mul_div_comm, mul_comm φ (p : ℝ), div_self (mul_ne_zero hp' hφ)]

/-- Integrate the Maynard profile in the hit coordinate on the unit
interval. For retained assignments that coordinate starts at zero. -/
@[expose]
public noncomputable def maynardHitSliceIntegral {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι)
    (x : ι → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, maynardProfile (fun i ↦ x i + if m = i then t else 0)

/-- The profile along a nonnegative coordinate line is integrable on
each finite interval with nonnegative endpoints. -/
private theorem hit_profile_line_integrable {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι)
    {x : ι → ℝ} (hx : 0 ≤ x) {q : ℝ} (hq : 0 ≤ q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ maynardProfile (fun i ↦ x i + if m = i then t / q else 0))
      MeasureTheory.volume a b := by
  obtain ⟨K, hK⟩ := maynard_profile_lipschitz_nonneg (ι := ι)
  let u (t : ℝ) (i : ι) := x i + if m = i then t / q else 0
  have hu : Continuous u :=
    continuous_pi fun i ↦ by
      by_cases h : m = i
      · simp only [u, ite_eq_left h]
        change Continuous ((fun _ : ℝ ↦ x i) + (fun t : ℝ ↦ t / q))
        exact continuous_const.add (continuous_id.div_const q)
      · simpa only [u, ite_eq_right h] using (continuous_const : Continuous (fun _ : ℝ ↦ x i + 0))
  have hum : Set.MapsTo u (Set.uIcc a b) (Set.Ici 0) := by
    rw [Set.uIcc_of_le hab]
    intro t ht i
    refine add_nonneg (hx i) ?_
    split
    · exact div_nonneg (ha.trans ht.1) hq
    · exact le_rfl
  exact (hK.continuousOn.comp hu.continuousOn hum).intervalIntegrable

/-- The averaged profile has a uniform sup-norm Lipschitz constant on
the nonnegative orthant. This allows the retained-pair kernel to be
replaced by its row sum at a controlled logarithmic movement cost. -/
public theorem maynard_hit_slice_lipschitz {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K : NNReal,
      ∀ (m : ι), LipschitzOnWith K (maynardHitSliceIntegral m) (Set.Ici 0 : Set (ι → ℝ)) := by
  obtain ⟨K, hK⟩ := maynard_profile_lipschitz_nonneg (ι := ι)
  refine ⟨K, fun m ↦ lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  let z (x : ι → ℝ) (t : ℝ) (i : ι) := x i + if m = i then t else 0
  have hint (u : ι → ℝ) (hu : 0 ≤ u) :
    IntervalIntegrable (fun t : ℝ ↦ maynardProfile (z u t)) MeasureTheory.volume 0 1 := by
    simpa only [z, div_one] using
      hit_profile_line_integrable m hu (q := 1) zero_le_one (a := 0) (b := 1) le_rfl zero_le_one
  change
    ‖(∫ t in (0 : ℝ)..1, maynardProfile (z x t)) - ∫ t in (0 : ℝ)..1, maynardProfile (z y t)‖ ≤ _
  rw [← intervalIntegral.integral_sub (hint x hx) (hint y hy)]
  have h :=
    intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t : ℝ ↦
      maynardProfile (z x t) - maynardProfile (z y t)) (a := 0) (b := 1) (C := (K : ℝ) * ‖x - y‖) ?_
  · rwa [sub_zero, abs_one, mul_one] at h
  · intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hz (u : ι → ℝ) (hu : 0 ≤ u) : z u t ∈ Set.Ici 0 := by
      intro i
      refine add_nonneg (hu i) ?_
      split
      · exact ht.1.le
      · exact le_rfl
    have he : z x t - z y t = x - y := by
      funext i
      change x i + (if m = i then t else 0) - (y i + (if m = i then t else 0)) = x i - y i
      exact add_sub_add_right_eq_sub _ _ _
    simpa only [he] using lipschitzOnWith_iff_norm_sub_le.mp hK (hz x hx) (hz y hy)

/-- The integrated slice is bounded by one on nonnegative inputs. -/
public theorem maynard_hit_slice_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι) {x : ι → ℝ}
    (hx : 0 ≤ x) : |maynardHitSliceIntegral m x| ≤ 1 := by
  have hb :=
    intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := 0) (b := 1) (f := fun t : ℝ ↦
      maynardProfile (fun i ↦ x i + if m = i then t else 0))
      (fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [Real.norm_eq_abs]
        refine maynard_profile_abs_le (fun i ↦ add_nonneg (hx i) ?_)
        split
        · exact ht.1.le
        · exact le_rfl)
  simpa only [maynardHitSliceIntegral, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hb

/-- The full logarithmic interval for a hit coordinate is the unit
slice integral multiplied by the sieve logarithm. -/
private theorem hit_slice_log_rescale {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ℕ} (hR : 1 < R)
    (m : ι) (r : ι → ℕ) :
    (∫ t in 0..Real.log R, maynardHitLogSlice R m r t) =
      Real.log R * maynardHitSliceIntegral m (fun i ↦ Real.log (r i) / Real.log R) := by
  let l := Real.log (R : ℝ)
  have hl : l ≠ 0 := (Real.log_pos (Nat.one_lt_cast.mpr hR)).ne'
  have hs :=
    intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (maynardHitLogSlice R m r) hl
  rw [mul_zero, mul_one, smul_eq_mul] at hs
  have hfun :
    (fun t : ℝ ↦ maynardHitLogSlice R m r (l * t)) = fun t : ℝ ↦
      maynardProfile (fun i ↦ Real.log (r i) / l + if m = i then t else 0) := by
    funext t
    simp only [maynardHitLogSlice, ← show l = Real.log R from rfl, mul_comm l t,
      mul_div_cancel_right₀ _ hl]
  rw [hfun] at hs
  change
    maynardHitSliceIntegral m (fun i ↦ Real.log (r i) / l) =
      l⁻¹ * ∫ t in 0..l, maynardHitLogSlice R m r t at hs
  rw [hs, ← mul_assoc, mul_inv_cancel₀ hl, one_mul]

/-- Removing the floor from the logarithmic cutoff in the hit integral
costs at most one. The profile vanishes once the total log-coordinate
reaches one, so the integral can then extend to the full unit slice. -/
public theorem maynard_hit_slice_cutoff_le {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ℕ}
    (hR : 1 < R) (m : ι) (r : ι → ℕ) (hr : ∀ i, 0 < r i) (hnR : (∏ i, r i) ≤ R) :
    let n := ∏ i, r i
    let L := R / n
    |(∫ t in 0..Real.log L, maynardHitLogSlice R m r t) -
          Real.log R * maynardHitSliceIntegral m (fun i ↦ Real.log (r i) / Real.log R)| ≤
      1 := by
  intro n L
  let l := Real.log (R : ℝ)
  let a := Real.log (L : ℝ)
  let b := l - Real.log (n : ℝ)
  let f := maynardHitLogSlice R m r
  have hl : 0 < l := Real.log_pos (Nat.one_lt_cast.mpr hR)
  have hn : 0 < n := Finset.prod_pos fun i _ ↦ hr i
  have hL₁ : 1 ≤ L := (Nat.le_div_iff_mul_le hn).mpr (by rwa [one_mul])
  have ha : 0 ≤ a := Real.log_natCast_nonneg _
  have hab : a ≤ b := by
    have h :=
      Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos (Nat.zero_lt_of_lt hL₁) hn))
        (Nat.cast_le.mpr (Nat.div_mul_le_self R n))
    push_cast only [Nat.cast_mul] at h
    rw [Real.log_mul (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hL₁).ne')
        (Nat.cast_ne_zero.mpr hn.ne')] at h
    exact le_sub_iff_add_le.mpr h
  have hbl : b ≤ l := sub_le_self _ (Real.log_natCast_nonneg _)
  have hba : b - a ≤ 1 := by
    have hbound : R ≤ (L * n) * 2 := by
      calc
        _ ≤ L * n + n := (Nat.lt_div_mul_add hn).le
        _ ≤ L * n + L * n :=
          add_le_add le_rfl (by simpa only [one_mul] using Nat.mul_le_mul_right n hL₁)
        _ = _ := by rw [mul_two]
    have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hR)) (Nat.cast_le.mpr hbound)
    push_cast only [Nat.cast_mul, Nat.cast_ofNat] at h
    have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hL₁).ne'
    have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [Real.log_mul (mul_ne_zero hLne hnne) (by norm_num only), Real.log_mul hLne hnne] at h
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have he := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
      linarith only [he]
    dsimp only [b, a, l]
    linarith only [h, hlog2]
  have hint {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : IntervalIntegrable f MeasureTheory.volume u v :=
    hit_profile_line_integrable m (fun i ↦ div_nonneg (Real.log_natCast_nonneg _) hl.le) hl.le hu
      huv
  have hzero : (∫ t in b..l, f t) = 0 := by
    refine
      (intervalIntegral.integral_congr (g := fun _ ↦ 0) ?_).trans intervalIntegral.integral_zero
    intro t ht
    rw [Set.uIcc_of_le hbl] at ht
    have hs :
      (∑ i, (Real.log (r i) / l + (if m = i then t / l else 0))) = (Real.log n + t) / l := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ←
        Real.log_prod (fun i _ ↦ Nat.cast_ne_zero.mpr (hr i).ne')]
      simp only [n, Nat.cast_prod, eq_comm (a := m), Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        add_div]
    have hc : 1 ≤ (Real.log n + t) / l :=
      (le_div_iff₀ hl).mpr
        (by
          rw [one_mul]
          have ht' : l - Real.log n ≤ t := ht.1
          linarith only [ht'])
    change maynardProfile (fun i ↦ Real.log (r i) / l + if m = i then t / l else 0) = 0
    simp only [maynardProfile, hs, maynard_cutoff_zero hc, zero_mul]
  rw [← hit_slice_log_rescale hR m r]
  change |(∫ t in 0..a, f t) - ∫ t in 0..l, f t| ≤ _
  rw [←
    intervalIntegral.integral_add_adjacent_intervals (hint le_rfl (ha.trans hab))
      (hint (ha.trans hab) hbl),
    hzero, add_zero, ←
    intervalIntegral.integral_add_adjacent_intervals (hint le_rfl ha) (hint ha hab),
    sub_add_cancel_left, abs_neg]
  have hbound :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1) (f := f)
      (fun t ht ↦ by
        rw [Set.uIoc_of_le hab] at ht
        rw [Real.norm_eq_abs]
        refine
          maynard_profile_abs_le
            (fun i ↦ add_nonneg (div_nonneg (Real.log_natCast_nonneg _) hl.le) ?_)
        split
        · exact div_nonneg (ha.trans ht.1.le) hl.le
        · exact le_rfl)
  have he : |∫ t in a..b, f t| ≤ b - a := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), one_mul] using hbound
  exact he.trans hba

/-- The integral main term factors through one common Euler factor.
After canceling the slope factors, each retained coefficient is the
cutoff hit integral divided by the retained root-count denominator. -/
public theorem maynard_hit_integral_main_euler {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W R : ℕ) (m : ι) :
    let P₀ := (Finset.range (R + 1)).filter Nat.Prime
    let P := maynardHitPrimeSupport (Fintype.card ι) W R
    let ω := affineSieveRootCount Finset.univ A B
    let J := maynardHitEulerFactor P₀ P (A m)
    let c (V : Finset ℕ) (a : ↥V → Option ι) :=
      (∏ p ∈ V, 1 / ((p : ℝ) - ω p)) *
        ∫ t in 0..Real.log (R / (∏ p ∈ V, p) : ℕ),
          maynardHitLogSlice R m (primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m)) t
    maynardHitIntegralMain A B W R m =
      J ^ 2 *
        ∑ V ∈ P.powerset with (∏ p ∈ V, p) ≤ R,
          ∑ a ∈ maynardHitAssignments A B m V,
            c V a *
              ∑ b ∈ maynardHitAssignments A B m V,
                c V b * ∏ p : ↥V, maynardHitCommonPair (A m) p.val (a p) (b p) := by
  intro P₀ P ω J c
  let U := P.powerset.filter fun V ↦ (∏ p ∈ V, p) ≤ R
  let Z (V : Finset ℕ) (a : ↥V → Option ι) :=
    (∏ p ∈ V, ((p : ℝ) / affinePrimeFactor (A m) p) / ((p : ℝ) - ω p)) *
      maynardHitEulerFactor P₀ (P \ V) (A m) *
      ∫ t in 0..Real.log (R / (∏ p ∈ V, p) : ℕ),
        maynardHitLogSlice R m (primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m)) t
  let K (V : Finset ℕ) (a b : ↥V → Option ι) :=
    ∏ p : ↥V, maynardHitCommonPair (A m) p.val (a p) (b p)
  change
    (∑ V ∈ U,
        ∑ a ∈ maynardHitAssignments A B m V,
          Z V a * ∑ b ∈ maynardHitAssignments A B m V, Z V b * K V a b) =
      _
  have hpoint (V : Finset ℕ) (hv : V ∈ U) (a : ↥V → Option ι) : Z V a = J * c V a := by
    have hVP := Finset.mem_powerset.mp (Finset.mem_filter.mp hv).1
    dsimp only [Z]
    rw [maynard_hit_retained_euler A B m P₀ P V hVP (Finset.filter_subset _ _)
        (fun p hp ↦ (Finset.mem_filter.mp hp).2),
      mul_assoc]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun V hV ↦ ?_
  change
    (∑ a ∈ maynardHitAssignments A B m V,
        Z V a * ∑ b ∈ maynardHitAssignments A B m V, Z V b * K V a b) =
      J ^ 2 *
        ∑ a ∈ maynardHitAssignments A B m V,
          c V a * ∑ b ∈ maynardHitAssignments A B m V, c V b * K V a b
  simp only [hpoint V hV, mul_assoc, ← Finset.mul_sum]
  rw [pow_two, mul_assoc]
  refine congrArg (J * ·) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ mul_left_comm _ _ _

/-- The unit-slice quadratic form obtained from the hit integral.
It keeps all retained choices and the signed pair kernel. The common
Euler factor and the square of the sieve logarithm are factored out. -/
@[expose]
public noncomputable def maynardHitUnitMain {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℕ)
    (W R : ℕ) (m : ι) : ℝ :=
  let P := maynardHitPrimeSupport (Fintype.card ι) W R
  let ω := affineSieveRootCount Finset.univ A B
  let c (V : Finset ℕ) (a : ↥V → Option ι) :=
    (∏ p ∈ V, 1 / ((p : ℝ) - ω p)) *
      maynardHitSliceIntegral m
        (fun i ↦ Real.log (primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m) i) / Real.log R)
  ∑ V ∈ P.powerset with (∏ p ∈ V, p) ≤ R,
    ∑ a ∈ maynardHitAssignments A B m V,
      c V a *
        ∑ b ∈ maynardHitAssignments A B m V,
          c V b * ∏ p : ↥V, maynardHitCommonPair (A m) p.val (a p) (b p)

/-- Replacing the floor cutoff by the unit slice costs one fewer
power of the sieve logarithm than the integral main term. The error
retains the square of the common Euler factor. -/
public theorem maynard_hit_integral_unit_error {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (A B : ι → ℕ) (m : ι) (W R : ℕ),
          (∀ i, (A i).Coprime (B i)) →
            1 < R →
              let P₀ := (Finset.range (R + 1)).filter Nat.Prime
              let P := maynardHitPrimeSupport (Fintype.card ι) W R
              let J := maynardHitEulerFactor P₀ P (A m)
              |maynardHitIntegralMain A B W R m -
                    (J * Real.log R) ^ 2 * maynardHitUnitMain A B W R m| ≤
                J ^ 2 * ((2 * Real.log R + 1) * (C * (1 + Real.log R) ^ (Fintype.card ι - 1))) := by
  obtain ⟨C, hC, hsum⟩ := maynard_hit_pair_weights_sum_le (ι := ι)
  refine ⟨C, hC, ?_⟩
  intro A B m W R hAB hR P₀ P J
  let l := Real.log (R : ℝ)
  let U := P.powerset.filter fun V ↦ (∏ p ∈ V, p) ≤ R
  let ω := affineSieveRootCount Finset.univ A B
  let w (V : Finset ℕ) := ∏ p ∈ V, 1 / ((p : ℝ) - ω p)
  let r (V : Finset ℕ) (a : ↥V → Option ι) := primeAssignmentTuple (fun p : ↥V ↦ (a p).getD m)
  let f (V : Finset ℕ) (a : ↥V → Option ι) :=
    ∫ t in 0..Real.log (R / (∏ p ∈ V, p) : ℕ), maynardHitLogSlice R m (r V a) t
  let g (V : Finset ℕ) (a : ↥V → Option ι) :=
    maynardHitSliceIntegral m (fun i ↦ Real.log (r V a i) / l)
  let Q (V : Finset ℕ) (a b : ↥V → Option ι) :=
    ∏ p : ↥V, maynardHitCommonPair (A m) p.val (a p) (b p)
  let A₀ := maynardHitAssignments A B m
  let S (t : (V : Finset ℕ) → (↥V → Option ι) → ℝ) :=
    ∑ V ∈ U, ∑ a ∈ A₀ V, (w V * t V a) * ∑ b ∈ A₀ V, (w V * t V b) * Q V a b
  have hs : S (fun V a ↦ l * g V a) = l ^ 2 * S g := by
    dsimp only [S]
    simp only [Finset.mul_sum, pow_two]
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2 * Fintype.card ι < p :=
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2, (Finset.mem_filter.mp hp).2.2⟩
  have hl : 0 ≤ l := Real.log_natCast_nonneg _
  have hpt (V : Finset ℕ) (hV : V ∈ U) :
    |(∑ a ∈ A₀ V, (w V * f V a) * ∑ b ∈ A₀ V, (w V * f V b) * Q V a b) -
          ∑ a ∈ A₀ V, (w V * (l * g V a)) * ∑ b ∈ A₀ V, (w V * (l * g V b)) * Q V a b| ≤
      (2 * l + 1) * ∏ p ∈ V, maynardHitPairWeight A B m p := by
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1
    have hpr (p : ℕ) (hp : p ∈ V) : p.Prime := (hP p (hsub hp)).1
    let z (p : ℕ) : ℝ := ((p : ℝ) / affinePrimeFactor (A m) p) / ((p : ℝ) - ω p)
    have hlocal (p : ℕ) (hp : p ∈ V) : 0 ≤ 1 / ((p : ℝ) - ω p) ∧ 1 / ((p : ℝ) - ω p) ≤ z p := by
      have hn := affine_sieve_root_count_le Finset.univ A B (hpr p hp) (fun i _ ↦ hAB i)
      have hk : Fintype.card ι ≤ 2 * Fintype.card ι := by
        rw [two_mul]; exact Nat.le_add_right _ _
      have hd : 0 < (p : ℝ) - ω p :=
        sub_pos.mpr
          (Nat.cast_lt.mpr ((hn.trans (Finset.card_univ.trans_le hk)).trans_lt (hP p (hsub hp)).2))
      have hφ : 0 < affinePrimeFactor (A m) p ∧ affinePrimeFactor (A m) p ≤ p := by
        rw [affinePrimeFactor]
        split
        · exact ⟨(hpr p hp).pos, le_rfl⟩
        · exact ⟨Nat.sub_pos_of_lt (hpr p hp).one_lt, Nat.sub_le _ _⟩
      exact
        ⟨div_nonneg zero_le_one hd.le,
          div_le_div_of_nonneg_right
            ((one_le_div (Nat.cast_pos.mpr hφ.1)).mpr (Nat.cast_le.mpr hφ.2)) hd.le⟩
    have hw : 0 ≤ w V := Finset.prod_nonneg fun p hp ↦ (hlocal p hp).1
    have hw' : w V ≤ ∏ p ∈ V, z p :=
      Finset.prod_le_prod₀ (fun p hp ↦ (hlocal p hp).1) (fun p hp ↦ (hlocal p hp).2)
    have hg (a : ↥V → Option ι) (_ : a ∈ A₀ V) : |w V * (l * g V a)| ≤ w V * l := by
      rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg hl]
      have h : |g V a| ≤ 1 :=
        maynard_hit_slice_abs_le m (fun i ↦ div_nonneg (Real.log_natCast_nonneg _) hl)
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg hw hl) h
    have he (a : ↥V → Option ι) (_ : a ∈ A₀ V) : |w V * f V a - w V * (l * g V a)| ≤ w V := by
      have hprod : (∏ i, r V a i) = ∏ p ∈ V, p := prime_assignment_prod _
      have hr (i : ι) : 0 < r V a i := by
        dsimp only [r, primeAssignmentTuple]
        exact Finset.prod_pos fun p _ ↦ (hpr _ p.property).pos
      have h :=
        maynard_hit_slice_cutoff_le hR m (r V a) hr (hprod.trans_le (Finset.mem_filter.mp hV).2)
      dsimp only at h
      rw [hprod] at h
      rw [← mul_sub, abs_mul, abs_of_nonneg hw]
      exact mul_le_of_le_one_right hw h
    let M := ∑ a ∈ A₀ V, ∑ b ∈ A₀ V, |Q V a b|
    have hM : 0 ≤ M := Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _
    have hfac : (∏ p ∈ V, z p) ^ 2 * M = ∏ p ∈ V, maynardHitPairWeight A B m p := by
      dsimp only [M, A₀, Q]
      rw [maynard_hit_pair_abs_mass A B m V hpr, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ ↦ by rw [maynardHitPairWeight, mul_assoc]
    have hu :=
      maynard_hit_pair_approx_le (A₀ V) (fun a ↦ w V * f V a) (fun a ↦ w V * (l * g V a)) (Q V) hg
        he
    refine hu.trans ?_
    calc
      _ = (2 * l + 1) * (w V ^ 2 * M) := by ring
      _ ≤ (2 * l + 1) * ((∏ p ∈ V, z p) ^ 2 * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw hw' 2) hM)
          (add_nonneg (mul_nonneg zero_le_two hl) zero_le_one)
      _ = _ := by rw [hfac]
  rw [maynard_hit_integral_main_euler]
  change |J ^ 2 * S f - (J * l) ^ 2 * S g| ≤ _
  rw [mul_pow, mul_assoc, ← hs, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg J)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  dsimp only [S]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
  rw [← Finset.mul_sum]
  exact
    mul_le_mul_of_nonneg_left (hsum A B m hAB P R (Nat.le_of_lt hR) hP)
      (add_nonneg (mul_nonneg zero_le_two hl) zero_le_one)

end PseudoPrime.AnalyticNumberTheory.AGP
