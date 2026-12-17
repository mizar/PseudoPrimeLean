/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortCells
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGrid
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeightedBoundary
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPsiError

/-! # Signed mass transfer at a logarithmic cutoff -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For a shifted psi error the middle-range normalization is exactly
the one used by the finite signed boundary checks. -/
theorem shiftedPsiError_corrected (t : ℝ) :
    shiftedPsiError (Real.log (2 * Real.pi)) t = correctedPsiError t := by
  rw [shiftedPsiError, correctedPsiError, neg_div, Real.exp_neg, div_eq_mul_inv _ (Real.exp _),
    mul_comm]

/-- With zero shift the boundary term is the uncorrected error, to which
the finite and sinc envelopes apply. -/
theorem shiftedPsiError_zero (t : ℝ) : shiftedPsiError 0 t = fixedPsiError t := by
  rw [shiftedPsiError, fixedPsiError, add_zero, Real.exp_half]

/-- If both endpoint trace values are bounded below by the unknown weight,
linear interpolation preserves that bound even across a sign change. -/
theorem signed_interpolation_min {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (x y : ℝ) :
    (1 - s) * min (3 * x) (-x) + s * min (3 * y) (-y) ≤
      min (3 * ((1 - s) * x + s * y)) (-((1 - s) * x + s * y)) := by
  refine le_min (signed_interpolation_le hs hu x y) ?_
  apply
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hu))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hs)).trans_eq
  ring

/-- A pointwise minorant for a single logarithmic cell transfers to the
increment of the signed prefix. The common Mangoldt factor is nonnegative,
and shifting both natural endpoints by one accounts for the half-open sum. -/
private theorem signed_cell_le (f v : ℝ → ℝ) (X : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hw :
      ∀ n : ℕ,
        a < Real.log n →
          Real.log n ≤ b →
          0 < n →
          v (Real.log n) ≤
            if (n.minFac : ℝ) ≤ X then 3 * f (Real.log n)
            else min (3 * f (Real.log n)) (-f (Real.log n))) :
    signedPairMass f X (⌊Real.exp a⌋₊ + 1) + logCellMass v a b ≤
      signedPairMass f X (⌊Real.exp b⌋₊ + 1) := by
  have he := Nat.succ_le_succ (Nat.floor_mono (Real.exp_le_exp.mpr hab))
  have hi :
    Finset.Ico (⌊Real.exp a⌋₊ + 1) (⌊Real.exp b⌋₊ + 1) =
      Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊ := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Ioc, Nat.succ_le_iff, Nat.lt_succ_iff]
  unfold signedPairMass logCellMass
  rw [← Finset.sum_range_add_sum_Ico _ he, hi]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
  have hn0 := (Nat.zero_le _).trans_lt hl
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have ha := (Real.lt_log_iff_exp_lt hp).mpr (Nat.lt_of_floor_lt hl)
  have hb := (Real.log_le_iff_le_exp hp).mpr ((Nat.le_floor_iff (Real.exp_pos _).le).mp hu)
  have hm : 0 ≤ 2 * (ArithmeticFunction.vonMangoldt n / Real.sqrt n) :=
    mul_nonneg zero_le_two (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
  have h := hw n ha hb hn0
  dsimp only
  split
  next hcut =>
    rw [ite_eq_left hcut] at h
    exact (mul_le_mul_of_nonneg_left h hm).trans_eq (by ring)
  next hcut =>
    rw [ite_eq_right hcut] at h
    exact
      le_min ((mul_le_mul_of_nonneg_left (h.trans (min_le_left _ _)) hm).trans_eq (by ring))
        ((mul_le_mul_of_nonneg_left (h.trans (min_le_right _ _)) hm).trans_eq (by ring))

/-- The known prefix ends at exp a. Until the cutoff t, every contributing
base is covered, even when exp t is itself a prime power. Above t the test
w only needs to minorize the two extreme trace contributions. -/
theorem signedPairMass_split {a t b X : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (hx : (⌊Real.exp t⌋₊ : ℝ) ≤ X) (f : ℝ → ℝ) {w : ℝ → ℝ}
    (hw : ∀ u ∈ Set.Ioc t b, w u ≤ min (3 * f u) (-f u)) :
    signedPairMass f X (⌊Real.exp a⌋₊ + 1) + logCellMass (fun u ↦ 3 * f u) a t + logCellMass w t b ≤
      signedPairMass f X (⌊Real.exp b⌋₊ + 1) := by
  have hl :=
    signed_cell_le f (fun u ↦ 3 * f u) X hat
      (by
        intro n _ hn hp
        have h :=
          (Nat.le_floor_iff (Real.exp_pos t).le).mpr
            ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hp)).mp hn)
        rw [ite_eq_left ((Nat.cast_le.mpr ((Nat.minFac_le hp).trans h)).trans hx)])
  have hr :=
    signed_cell_le f w X htb
      (by
        intro n hn hu _
        have h := hw _ ⟨hn, hu⟩
        split
        · exact h.trans (min_le_left _ _)
        exact h)
  exact (add_le_add hl le_rfl).trans hr

/-- For adjacent passed and unknown cells, subtract the four outer integrated
error costs and retain the signed cutoff contribution. The upper support
value vanishes and the lower endpoint can use its own sharper estimate. -/
theorem signedPairMass_cells {a t b c X M p q r s L R P A Z : ℝ} {f w : ℝ → ℝ} (hat : a ≤ t)
    (htb : t ≤ b) (hx : (⌊Real.exp t⌋₊ : ℝ) ≤ X)
    (hw : ∀ u ∈ Set.Icc t b, w u ≤ min (3 * f u) (-f u)) (hz : w b = 0)
    (hm : ∀ u ∈ Set.Icc a b, |integratedPsiError c u| ≤ M)
    (hl : LogCellLower (fun u ↦ 3 * f u) c a t p q L) (hr : LogCellLower w c t b r s R)
    (hp : P ≤ signedPairMass f X (⌊Real.exp a⌋₊ + 1))
    (ha : A ≤ -(2 * shiftedPsiError c a * (3 * f a))) (ht : Z ≤ shiftedPsiError c t) :
    P + L + R + A + 2 * Z * (3 * f t - w t) -
        M * (|2 * p - 3 * f a| + |2 * q - 3 * f t| + |2 * r - w t| + |2 * s|) ≤
      signedPairMass f X (⌊Real.exp b⌋₊ + 1) := by
  have hab := hat.trans htb
  have hmid := hm t ⟨hat, htb⟩
  have h1 := hl.endpoints (hm a ⟨le_rfl, hab⟩) hmid
  have h2 := hr.endpoints hmid (hm b ⟨hab, le_rfl⟩)
  rw [hz, sub_zero, mul_zero] at h2
  have gap := sub_nonneg.mpr ((hw t ⟨le_rfl, htb⟩).trans (min_le_left _ _))
  apply le_trans _ (signedPairMass_split hat htb hx f (w := w) fun u hu ↦ hw u ⟨hu.1.le, hu.2⟩)
  linarith only [hp, h1, h2, ha, mul_le_mul_of_nonneg_right ht gap]

/-- At the fixed cutoff use the corrected signed boundary and the RH
integrated bound. This supplies the explicit mass threshold for a staircase
without leaving any assumption on the psi error at the cutoff. -/
theorem fixedBoundary_mass {a t b X p q r s L R P A : ℝ} {m : ℕ} {z : ℤ} {f w : ℝ → ℝ}
    (hRH : RiemannHypothesis) (ha0 : 12.1 ≤ a) (hat : a ≤ t) (htb : t ≤ b)
    (hcut : CorrectedBoundary m z) (hm : 0 < m) (hlo : Real.log m ≤ t)
    (hhi : t < Real.log ((m : ℝ) + 1)) (hx : (m : ℝ) ≤ X)
    (hw : ∀ u ∈ Set.Icc t b, w u ≤ min (3 * f u) (-f u)) (hz : w b = 0)
    (hl : LogCellLower (fun u ↦ 3 * f u) (Real.log (2 * Real.pi)) a t p q L)
    (hr : LogCellLower w (Real.log (2 * Real.pi)) t b r s R)
    (hp : P ≤ signedPairMass f X (⌊Real.exp a⌋₊ + 1))
    (ha : A ≤ -(2 * correctedPsiError a * (3 * f a))) :
    P + L + R + A + 2 * (-(z : ℝ) / 1000) * (3 * f t - w t) -
        0.049 * (|2 * p - 3 * f a| + |2 * q - 3 * f t| + |2 * r - w t| + |2 * s|) ≤
      signedPairMass f X (⌊Real.exp b⌋₊ + 1) := by
  have hlt := (Real.lt_log_iff_exp_lt (add_pos (Nat.cast_pos.mpr hm) zero_lt_one)).mp hhi
  have hf : ⌊Real.exp t⌋₊ ≤ m :=
    Nat.le_of_lt_succ ((Nat.floor_lt (Real.exp_pos t).le).mpr (by rwa [Nat.cast_succ]))
  refine
    signedPairMass_cells hat htb ((Nat.cast_le.mpr hf).trans hx) hw hz
      (fun u hu ↦ (integratedPsiError_corrected hRH (ha0.trans hu.1)).le) hl hr hp ?_ ?_
  · rwa [shiftedPsiError_corrected]
  rw [shiftedPsiError_corrected]
  exact hcut.at_log hm hlo hhi.le

end PseudoPrime.PrimeTestBounds.MillerRabin
