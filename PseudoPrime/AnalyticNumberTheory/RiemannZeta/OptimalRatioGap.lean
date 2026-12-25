/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSieveFourier

/-! # Separation of frequency ratios with a common gcd -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Equal cross products at fixed positive gcd force equality of the
denominators by taking gcd with their product, then of the numerators. -/
private theorem ratio_cross_ne {p q : ℕ × ℕ} {l : ℕ} (hl : 0 < l) (hp : p.1.gcd p.2 = l)
    (hq : q.1.gcd q.2 = l) (hn : 0 < p.2) (hne : p ≠ q) : p.1 * q.2 ≠ p.2 * q.1 := by
  intro he
  have h := congrArg (fun t ↦ Nat.gcd t (p.2 * q.2)) he
  change Nat.gcd (p.1 * q.2) (p.2 * q.2) = Nat.gcd (p.2 * q.1) (p.2 * q.2) at h
  rw [Nat.gcd_mul_right, Nat.gcd_mul_left, hp, hq, Nat.mul_comm p.2 l] at h
  have hd := Nat.eq_of_mul_eq_mul_left hl h
  rw [hd, Nat.mul_comm p.1 p.2] at he
  exact hne (Prod.ext (Nat.eq_of_mul_eq_mul_left hn he) hd.symm)

/-- Two unequal natural multiples of k differ by at least k.
This supplies the determinant bound after casting to the reals. -/
private theorem ratio_multiple_gap {k a b : ℕ} (ha : k ∣ a) (hb : k ∣ b) (hne : a ≠ b) :
    (k : ℝ) ≤ |(a : ℝ) - b| := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.le)), ← Nat.cast_sub h.le,
      Nat.cast_le]
    exact Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hb ha)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.le)), ← Nat.cast_sub h.le, Nat.cast_le]
    exact Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub ha hb)

/-- At fixed positive gcd l, the determinant of distinct pairs with
positive denominators is a nonzero multiple of l². -/
private theorem ratio_det_lower {p q : ℕ × ℕ} {l : ℕ} (hl : 0 < l) (hp : p.1.gcd p.2 = l)
    (hq : q.1.gcd q.2 = l) (hn : 0 < p.2) (hne : p ≠ q) :
    (l : ℝ) ^ 2 ≤ |(p.1 : ℝ) * q.2 - (p.2 : ℝ) * q.1| := by
  have h :=
    ratio_multiple_gap (Nat.mul_dvd_mul (Nat.gcd_dvd_left p.1 p.2) (Nat.gcd_dvd_right q.1 q.2))
      (Nat.mul_dvd_mul (Nat.gcd_dvd_right p.1 p.2) (Nat.gcd_dvd_left q.1 q.2))
      (ratio_cross_ne hl hp hq hn hne)
  rw [hp, hq, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ← sq] at h
  exact h

/-- A frequency pair (j,n) lies in the two half-open dyadic intervals
with upper limits D and V and has common divisor exactly l. -/
@[expose]
def RatioPair (D V : ℝ) (l : ℕ) (p : ℕ × ℕ) : Prop :=
  (p.1 : ℝ) ∈ Set.Ioc (D / 2) D ∧ (p.2 : ℝ) ∈ Set.Ioc (V / 2) V ∧ p.1.gcd p.2 = l

/-- Scale the frequency j/n by V/D so that the points of one block
lie in the same fixed interval regardless of the dyadic sizes. -/
@[expose]
noncomputable def sieveRatio (D V : ℝ) (p : ℕ × ℕ) : ℝ :=
  (p.1 : ℝ) / p.2 * (V / D)

/-- The half-open dyadic restrictions put the scaled frequency
strictly between 1/2 and 2, the range used for subdivision. -/
theorem sieve_ratio_range {p : ℕ × ℕ} {D V : ℝ} {l : ℕ} (hd : 0 < D) (hv : 0 < V)
    (hp : RatioPair D V l p) : sieveRatio D V p ∈ Set.Ioo (1 / 2) 2 := by
  have hn := (half_pos hv).trans hp.2.1.1
  unfold sieveRatio
  rw [div_mul_div_comm, Set.mem_Ioo, lt_div_iff₀ (mul_pos hn hd), div_lt_iff₀ (mul_pos hn hd)]
  constructor
  · linarith only [mul_lt_mul_of_pos_right hp.1.1 hv, mul_le_mul_of_nonneg_right hp.2.1.2 hd.le]
  · linarith only [mul_le_mul_of_nonneg_right hp.1.2 hv.le, mul_lt_mul_of_pos_right hp.2.1.1 hd]

/-- The distance between distinct scaled frequencies at fixed gcd
is at least 1/M, where M = DV/l². Bound both denominators by V. -/
theorem sieve_ratio_gap {p q : ℕ × ℕ} {D V : ℝ} {l : ℕ} (hd : 0 < D) (hv : 0 < V) (hl : 0 < l)
    (hp : RatioPair D V l p) (hq : RatioPair D V l q) (hne : p ≠ q) :
    1 / (D * V / (l : ℝ) ^ 2) ≤ |sieveRatio D V p - sieveRatio D V q| := by
  have hn := (half_pos hv).trans hp.2.1.1
  have hm := (half_pos hv).trans hq.2.1.1
  have ht := ratio_det_lower hl hp.2.2 hq.2.2 (Nat.cast_pos.mp hn) hne
  have he :=
    div_le_div₀ (abs_nonneg _) ht (mul_pos hn hm) (mul_le_mul hp.2.1.2 hq.2.1.2 hm.le hv.le)
  unfold sieveRatio
  rw [← sub_mul, abs_mul, abs_of_pos (div_pos hv hd), div_sub_div _ _ hn.ne' hm.ne', abs_div,
    abs_of_pos (mul_pos hn hm)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (div_pos hv hd).le)
  rw [one_div, inv_div, div_mul_div_comm, mul_comm D V, mul_assoc V V D, mul_comm V (V * D),
    mul_div_mul_right _ _ hv.ne']

/-- Divide a positive multiple by l to put its quotient in the
integer interval used to count the reduced pairs. -/
private theorem ratio_quotient_mem {l n : ℕ} {T : ℝ} (hl : 0 < l) (ht : 0 < T)
    (hn : (n : ℝ) ∈ Set.Ioc (T / 2) T) (h : l ∣ n) : n / l ∈ Finset.Ioc 0 ⌊T / (l : ℝ)⌋₊ := by
  refine
    Finset.mem_Ioc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd (Nat.cast_pos.mp ((half_pos ht).trans hn.1)) h) hl,
        Nat.le_floor ?_⟩
  rw [Nat.cast_div_charZero h]
  exact div_le_div_of_nonneg_right hn.2 (Nat.cast_nonneg _)

/-- Dividing both coordinates by their common gcd is injective
on the fixed-gcd slice, by reconstruction from the quotients. -/
private theorem ratio_recover {p : ℕ × ℕ} {l : ℕ} (hp : p.1.gcd p.2 = l) :
    (l * (p.1 / l), l * (p.2 / l)) = p := by
  rw [← hp, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

/-- A frequency slice has at most DV/l² points. Count quotient pairs
in a rectangle before imposing coprimality or lower cutoffs. -/
theorem sieve_ratio_card {t : Finset (ℕ × ℕ)} {D V : ℝ} {l : ℕ} (hd : 0 < D) (hv : 0 < V)
    (hl : 0 < l) (hp : ∀ p ∈ t, RatioPair D V l p) : (t.card : ℝ) ≤ D * V / (l : ℝ) ^ 2 := by
  let r := Finset.Ioc 0 ⌊D / (l : ℝ)⌋₊ ×ˢ Finset.Ioc 0 ⌊V / (l : ℝ)⌋₊
  have hr : t.card ≤ r.card := by
    apply Finset.card_le_card_of_injOn (fun p ↦ (p.1 / l, p.2 / l))
    · intro p h
      obtain ⟨ha, hb, he⟩ := hp p h
      have h₁ := Nat.gcd_dvd_left p.1 p.2
      have h₂ := Nat.gcd_dvd_right p.1 p.2
      rw [he] at h₁ h₂
      exact Finset.mem_product.mpr ⟨ratio_quotient_mem hl hd ha h₁, ratio_quotient_mem hl hv hb h₂⟩
    · intro p ha q hb he
      exact
        (ratio_recover (hp p ha).2.2).symm.trans
          ((congrArg (fun a : ℕ × ℕ ↦ (l * a.1, l * a.2)) he).trans (ratio_recover (hp q hb).2.2))
  unfold r at hr
  rw [Finset.card_product, Nat.card_Ioc, Nat.card_Ioc, Nat.sub_zero, Nat.sub_zero] at hr
  refine (Nat.cast_le.mpr hr).trans ?_
  rw [Nat.cast_mul, sq, ← div_mul_div_comm]
  have he : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  exact
    mul_le_mul (Nat.floor_le (div_pos hd he).le) (Nat.floor_le (div_pos hv he).le)
      (Nat.cast_nonneg _) (div_pos hd he).le

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
