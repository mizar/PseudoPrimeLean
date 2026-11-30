/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.CharacterLogDifferences
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ExponentialCommonFactorCountBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimitiveComparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Integrating the unweighted character sum over a finite interval -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- The unsmoothed character sum of the von Mangoldt function up to `x`.
It is the prefix used to recover log-weighted differences by integration. -/
noncomputable def characterMangoldtSum {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n

/-- Inducing a primitive character to a nonzero level changes its unweighted
Mangoldt sum by at most `ω(q) * log x` for `x ≥ 1`. The two character values
agree on units, and the remaining prime-power contributions are counted once
per prime dividing the ambient modulus. -/
theorem norm_characterMangoldt_sub_primitive {q : ℕ} (hq : q ≠ 0) (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 1 ≤ x) :
    ‖characterMangoldtSum x χ - characterMangoldtSum x χ.primitiveCharacter‖ ≤
      (q.primeFactors.card : ℝ) * Real.log x := by
  classical
  unfold characterMangoldtSum
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine
    le_trans
      (Finset.sum_le_sum (g := fun n ↦
        if Nat.Coprime n q then 0 else ArithmeticFunction.vonMangoldt n) ?_)
      ?_
  · intro n _
    rw [← mul_sub, apply_eq_primitiveCharacter_or_zero χ]
    by_cases h : n.Coprime q
    · rw [ite_eq_left h, ite_eq_left h, sub_self, mul_zero, norm_zero]
    · rw [ite_eq_right h, ite_eq_right h, zero_sub, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact
        mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
          (χ.primitiveCharacter.norm_le_one _)
  · have h := sum_vonMangoldt_not_coprime_le_card_mul_log hq hx
    simpa only [Finset.sum_filter, ite_not] using h

/-- A positive lower cutoff permits the reciprocal kernel to be integrated
after its step at `v`. The value at the step is immaterial for volume. -/
private theorem integral_inv_after {a b v : ℝ} (ha : 0 < a) (hab : a ≤ b) (hv : v ≤ b) :
    (∫ t in a..b, Set.indicator (Set.Ici v) (fun t : ℝ ↦ t⁻¹) t) = Real.log (b / max a v) := by
  have hav : a ≤ max a v := le_max_left _ _
  have hb : max a v ≤ b := max_le hab hv
  calc
    _ = ∫ t in a..b, Set.indicator (Set.Ioi v) (fun t : ℝ ↦ t⁻¹) t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume v] with t hne _
      by_cases ht : v < t
      · rw [Set.indicator_of_mem ht.le, Set.indicator_of_mem ht]
      · have htv : t < v := lt_of_le_of_ne (le_of_not_gt ht) hne
        rw [Set.indicator_of_notMem (not_le_of_gt htv), Set.indicator_of_notMem ht]
    _ = ∫ t in max a v..b, t⁻¹ := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hb,
        MeasureTheory.integral_indicator measurableSet_Ioi,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioi]
      congr 2
      ext t
      constructor
      · rintro ⟨hvt, hat, htb⟩
        exact ⟨max_lt hat hvt, htb⟩
      · rintro ⟨ht, htb⟩
        exact ⟨(le_max_right a v).trans_lt ht, hav.trans_lt ht, htb⟩
    _ = _ := integral_inv_of_pos (ha.trans_le hav) (ha.trans_le hab)

/-- Integrating an unsmoothed character prefix against the reciprocal kernel
from `a` to `b` gives the difference of the logarithmically weighted sums.
Expand over the finite prefix at `b` and integrate each clipped reciprocal. -/
theorem character_log_sub_eq_integral {q : ℕ} (χ : DirichletCharacter ℂ q) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    characterLogWeightedSum b χ - characterLogWeightedSum a χ =
      ∫ t in a..b, ((t⁻¹ : ℝ) : ℂ) * characterMangoldtSum t χ := by
  let S := Finset.Ioc 0 ⌊b⌋₊
  let c := fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ) * χ n
  let f := fun n : ℕ ↦ fun t : ℝ ↦
    c n * ((Set.indicator (Set.Ici (n : ℝ)) (fun u : ℝ ↦ u⁻¹) t : ℝ) : ℂ)
  have hprefix :
    (∫ t in a..b, ((t⁻¹ : ℝ) : ℂ) * characterMangoldtSum t χ) = ∫ t in a..b, ∑ n ∈ S, f n t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht₀ := ha.trans_le ht.1
    have he : (S.filter fun n : ℕ ↦ (n : ℝ) ≤ t) = Finset.Ioc 0 ⌊t⌋₊ := by
      ext n
      simp only [S, Finset.mem_filter, Finset.mem_Ioc, Nat.le_floor_iff ht₀.le,
        Nat.le_floor_iff (ha.trans_le hab).le]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
    change ((t⁻¹ : ℝ) : ℂ) * (∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, c n) = _
    rw [← he, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : (n : ℝ) ≤ t
    · rw [ite_eq_left hn]
      exact
        (mul_comm _ _).trans
          (congrArg (c n * ·) (congrArg Complex.ofReal (Set.indicator_of_mem hn _)).symm)
    · rw [ite_eq_right hn]
      dsimp only [f]
      rw [Set.indicator_of_notMem hn, Complex.ofReal_zero, mul_zero]
  have hInt (n : ℕ) : IntervalIntegrable (f n) MeasureTheory.volume a b := by
    have hi : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) MeasureTheory.volume a b :=
      (continuousOn_inv₀.mono
          (fun t ht ↦ (ha.trans_le (Set.uIcc_of_le hab ▸ ht).1).ne')).intervalIntegrable
    have hj :
      IntervalIntegrable (Set.indicator (Set.Ici (n : ℝ)) (fun t : ℝ ↦ t⁻¹)) MeasureTheory.volume a
        b :=
      intervalIntegrable_iff.mpr (hi.def'.indicator measurableSet_Ici)
    have hk :
      IntervalIntegrable (fun t ↦ (↑(Set.indicator (Set.Ici (n : ℝ)) (fun u : ℝ ↦ u⁻¹) t) : ℂ))
        MeasureTheory.volume a b :=
      ⟨hj.1.ofReal, hj.2.ofReal⟩
    exact hk.const_mul _
  rw [hprefix, intervalIntegral.integral_finsetSum (fun n _ ↦ hInt n)]
  rw [← sum_log_difference_weight_mul_character χ hab]
  apply Finset.sum_congr rfl
  intro n hn
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1
  have hnb : (n : ℝ) ≤ b := (Nat.le_floor_iff (ha.trans_le hab).le).mp (Finset.mem_Ioc.mp hn).2
  dsimp only [f]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_inv_after ha hab hnb]
  have haCut : n ≤ ⌊a⌋₊ ↔ (n : ℝ) ≤ a := Nat.le_floor_iff ha.le
  by_cases hnA : (n : ℝ) ≤ a
  · rw [ite_eq_left (haCut.mpr hnA), max_eq_left hnA]
    simp only [logWeightedMangoldtTerm, Complex.ofReal_sub, Complex.ofReal_mul, c]
    rw [← mul_sub, ← Complex.ofReal_sub, ←
      Real.log_div (div_pos (ha.trans_le hab) hn₀).ne' (div_pos ha hn₀).ne']
    have hratio : b / (n : ℝ) / (a / (n : ℝ)) = b / a := by field_simp [hn₀.ne']
    rw [hratio]
    ring
  · rw [ite_eq_right (fun h ↦ hnA (haCut.mp h)), max_eq_right (le_of_not_ge hnA)]
    simp only [logWeightedMangoldtTerm, sub_zero, Complex.ofReal_mul, c]
    ring

/-- An unsmoothed bound proportional to `t / log t` controls the log-weighted
half-interval difference. On this interval the reciprocal kernel cancels `t`,
and `log (x / 2)` bounds the remaining denominator from below. -/
theorem character_half_log_le_of_mangoldt {q : ℕ} (χ : DirichletCharacter ℂ q) {x A : ℝ}
    (hx : 1 < x / 2) (hA : 0 ≤ A)
    (h : ∀ t ∈ Set.Icc (x / 2) x, ‖characterMangoldtSum t χ‖ ≤ A * t / Real.log t) :
    ‖characterLogWeightedSum x χ - characterLogWeightedSum (x / 2) χ‖ ≤
      (A / 2) * x / Real.log (x / 2) := by
  have hx₀ : 0 < x / 2 := zero_lt_one.trans hx
  have hle : x / 2 ≤ x := by linarith only [hx₀]
  rw [character_log_sub_eq_integral χ hx₀ hle]
  have hnorm :
    ∀ t ∈ Set.uIoc (x / 2) x,
      ‖((t⁻¹ : ℝ) : ℂ) * characterMangoldtSum t χ‖ ≤ A / Real.log (x / 2) := by
    intro t ht
    rw [Set.uIoc_of_le hle] at ht
    have ht₀ := hx₀.trans ht.1
    have hlog := Real.log_le_log hx₀ ht.1.le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht₀.le)]
    calc
      _ ≤ t⁻¹ * (A * t / Real.log t) :=
        mul_le_mul_of_nonneg_left (h t ⟨ht.1.le, ht.2⟩) (inv_nonneg.mpr ht₀.le)
      _ = A / Real.log t := by field_simp [ht₀.ne']
      _ ≤ _ := div_le_div_of_nonneg_left hA (Real.log_pos hx) hlog
  have habs : |x - x / 2| = x / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
  calc
    _ ≤ (A / Real.log (x / 2)) * |x - x / 2| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    _ = _ := by
      rw [habs]; ring

/-- Split an initial integer interval at an intermediate cutoff. -/
private theorem sum_prefix_split {G : Type*} [AddCommMonoid G] (f : ℕ → G) {a b : ℕ} (hab : a ≤ b) :
    (∑ n ∈ Finset.Ioc 0 a, f n) + (∑ n ∈ Finset.Ioc a b, f n) = ∑ n ∈ Finset.Ioc 0 b, f n := by
  have hd : Disjoint (Finset.Ioc 0 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    exact fun n hn hm ↦ (not_lt_of_ge (Finset.mem_Ioc.mp hn).2) (Finset.mem_Ioc.mp hm).1
  rw [← Finset.sum_union hd]
  congr 1
  apply Finset.ext
  intro n
  simp only [Finset.mem_union, Finset.mem_Ioc]
  omega

/-- Between two real cutoffs the unweighted character prefix changes by at
most the number of new integers times `log b`. The von Mangoldt weight
of each new integer is at most that logarithm. -/
theorem norm_characterMangoldt_interval {q : ℕ} (χ : DirichletCharacter ℂ q) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    ‖characterMangoldtSum b χ - characterMangoldtSum a χ‖ ≤
      ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) * Real.log b := by
  have hfloor := Nat.floor_mono hab
  unfold characterMangoldtSum
  rw [← sum_prefix_split _ hfloor, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, Real.log b := by
      apply Finset.sum_le_sum
      intro n hn
      have hn₀ : 0 < n := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1
      have hnb := (Nat.le_floor_iff (ha.trans hab)).mp (Finset.mem_Ioc.mp hn).2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact
        (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
          (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr hn₀) hnb))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]

/-- A short logarithmic difference recovers the unsmoothed prefix after
division by `log(b/a)`. The error costs at most `log b` for each integer
crossed between `a` and `b`. -/
theorem norm_characterMangoldt_le_log_difference {q : ℕ} (χ : DirichletCharacter ℂ q) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ‖characterMangoldtSum a χ‖ ≤
      ‖characterLogWeightedSum b χ - characterLogWeightedSum a χ‖ / Real.log (b / a) +
        ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) * Real.log b := by
  let g (n : ℕ) : ℂ :=
    ((logWeightedMangoldtTerm b n - (if n ≤ ⌊a⌋₊ then logWeightedMangoldtTerm a n else 0) : ℝ) :
        ℂ) *
      χ n
  let l := Real.log (b / a)
  have hl : 0 < l := Real.log_pos ((one_lt_div ha).mpr hab)
  have hf := Nat.floor_mono hab.le
  have h₁ : (∑ n ∈ Finset.Ioc 0 ⌊a⌋₊, g n) = (l : ℂ) * characterMangoldtSum a χ := by
    rw [characterMangoldtSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1
    have hb₀ := ha.trans hab
    dsimp only [g]
    rw [ite_eq_left (Finset.mem_Ioc.mp hn).2]
    simp only [logWeightedMangoldtTerm, ← mul_sub]
    rw [← Real.log_div (div_pos hb₀ hn₀).ne' (div_pos ha hn₀).ne']
    have he : b / (n : ℝ) / (a / (n : ℝ)) = b / a := by field_simp [hn₀.ne']
    rw [he, Complex.ofReal_mul]
    ring
  have h₂ : ‖∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, g n‖ ≤ l * (((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) * Real.log b) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, l * Real.log b := by
        apply Finset.sum_le_sum
        intro n hn
        have hn₀ : (0 : ℝ) < n :=
          Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1)
        have hna : a < (n : ℝ) :=
          lt_of_not_ge fun h ↦
            (not_le_of_gt (Finset.mem_Ioc.mp hn).1) ((Nat.le_floor_iff ha.le).mpr h)
        have hnb := (Nat.le_floor_iff (ha.trans hab).le).mp (Finset.mem_Ioc.mp hn).2
        have hlo := Real.log_nonneg ((one_le_div hn₀).mpr hnb)
        have hhi :=
          Real.log_le_log (div_pos (ha.trans hab) hn₀)
            (div_le_div_of_nonneg_left (ha.trans hab).le ha hna.le)
        dsimp only [g]
        rw [ite_eq_right (not_le_of_gt (Finset.mem_Ioc.mp hn).1), sub_zero, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, logWeightedMangoldtTerm,
          abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hlo)]
        refine
          (mul_le_of_le_one_right (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hlo)
                (χ.norm_le_one _)).trans
            ?_
        rw [mul_comm l]
        exact
          mul_le_mul (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hn₀ hnb)) hhi hlo
            (Real.log_nonneg
              ((Nat.one_le_cast.mpr ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1)).trans hnb))
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]; ring
  have he := sum_log_difference_weight_mul_character χ hab.le
  change (∑ n ∈ Finset.Ioc 0 ⌊b⌋₊, g n) = _ at he
  rw [← sum_prefix_split _ hf, h₁] at he
  have hn :=
    norm_sub_le (characterLogWeightedSum b χ - characterLogWeightedSum a χ)
      (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, g n)
  rw [← he, add_sub_cancel_right, he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hl] at hn
  change ‖characterMangoldtSum a χ‖ ≤ _ / l + _
  apply (mul_le_mul_iff_right₀ hl).mp
  rw [mul_add, mul_div_cancel₀ _ hl.ne']
  linarith only [hn, h₂]

/-- At a cutoff of at least one, use a forward interval of length `sqrt x`
to recover the unsmoothed sum from a logarithmic difference. The divisor
`log(b/x)` costs at most `sqrt x + 1` after inversion. -/
theorem norm_characterMangoldt_le_sqrt_window {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 1 ≤ x) :
    let b := x + Real.sqrt x
    ‖characterMangoldtSum x χ‖ ≤
      (Real.sqrt x + 1) *
        (‖characterLogWeightedSum b χ - characterLogWeightedSum x χ‖ + Real.log b) := by
  let s := Real.sqrt x
  let b := x + s
  have hx₀ := zero_lt_one.trans_le hx
  have hs : 0 < s := Real.sqrt_pos.mpr hx₀
  have hb : x < b := lt_add_of_pos_right _ hs
  have hb₀ := hx₀.trans hb
  have hl : 0 < Real.log (b / x) := Real.log_pos ((one_lt_div hx₀).mpr hb)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx₀ hb₀)
  rw [Real.log_div hx₀.ne' hb₀.ne'] at hlog
  have hratio : s / b ≤ Real.log (b / x) := by
    rw [Real.log_div hb₀.ne' hx₀.ne',
      show s = b - x by
        dsimp only [b]; ring,
      sub_div, div_self hb₀.ne']
    linarith only [hlog]
  have hsInv : 1 / Real.log (b / x) ≤ s + 1 := by
    have h := one_div_le_one_div_of_le (div_pos hs hb₀) hratio
    rw [one_div_div] at h
    have he : b / s = s + 1 := by
      rw [show b = s ^ 2 + s by
          dsimp only [b, s]; rw [Real.sq_sqrt hx₀.le],
        add_div, pow_two, mul_div_cancel_right₀ _ hs.ne', div_self hs.ne']
    exact h.trans_eq he
  have hcount : ((⌊b⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) ≤ s + 1 := by
    rw [Nat.cast_sub (Nat.floor_mono hb.le)]
    have hlo := Nat.lt_floor_add_one x
    have hhi := Nat.floor_le hb₀.le
    change (⌊x + s⌋₊ : ℝ) ≤ x + s at hhi
    linarith only [hlo, hhi]
  have h := norm_characterMangoldt_le_log_difference χ hx₀ hb
  refine h.trans ?_
  rw [div_eq_mul_one_div, mul_add, mul_comm (s + 1) ‖_‖]
  exact
    add_le_add (mul_le_mul_of_nonneg_left hsInv (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hcount (Real.log_nonneg (hx.trans hb.le)))

end PseudoPrime.AnalyticNumberTheory.Arithmetic
