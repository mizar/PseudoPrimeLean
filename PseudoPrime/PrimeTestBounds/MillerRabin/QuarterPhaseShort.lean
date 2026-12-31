/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPhaseRotation644
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPhaseArithmetic644

/-! # Small integer certificates for the low-zero phases

These helpers are private to the two coefficient families and their endpoint bounds.
-/

set_option linter.privateModule false

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Sum integer ticks on a finite index type by exposing one coordinate per step.
This avoids computing an enumeration of the same ordinates at each endpoint. -/
private def phaseTicks : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => f 0 + phaseTicks n (fun i ↦ f i.succ)

/-- Splitting off index zero identifies the tick sum with the mathematical sum.
The equality also applies to the curvature and mass bounds. -/
private theorem phase_ticks_eq (n : ℕ) (f : Fin n → ℤ) : phaseTicks n f = ∑ i, f i := by
  induction n with
  | zero => exact (Fin.sum_univ_zero f).symm
  | succ n ih => rw [phaseTicks, Fin.sum_univ_succ, ih]

/-- Evaluate n consecutive coefficients starting at j in powers of the
reciprocal v. The extra factor of v accounts for the denominator degree. -/
private def recipHorner (G : ℤ) (V : Analysis.IntegerInterval × Analysis.IntegerInterval)
    (B : ℕ → Analysis.IntegerInterval) : ℕ → ℕ → Analysis.IntegerInterval × Analysis.IntegerInterval
  | 0, _ => (⟨0, 0⟩, ⟨0, 0⟩)
  | n + 1, j =>
    let w := recipHorner G V B n (j + 1)
    Analysis.roundedComplexProduct G V ((B j).add w.1, w.2)

/-- Each step multiplies by v after adding the next real coefficient. Induction
gives an enclosure for the six reciprocal powers without positive powers of the pole. -/
private theorem recip_horner_sound {G : ℤ} (hG : 0 < G)
    {V : Analysis.IntegerInterval × Analysis.IntegerInterval} {v : ℂ}
    (hv : Analysis.complexIntervalContains V.1 V.2 G v) {B : ℕ → Analysis.IntegerInterval}
    {c : ℕ → ℝ} (hb : ∀ j, (B j).Contains G (c j)) (n a : ℕ) :
    let H := recipHorner G V B n a
    Analysis.complexIntervalContains H.1 H.2 G
      (∑ j ∈ Finset.range n, (c (a + j) : ℂ) * v ^ (j + 1)) := by
  induction n generalizing a with
  | zero =>
    simp only [recipHorner, Finset.sum_range_zero, Analysis.complexIntervalContains,
      Complex.zero_re, Complex.zero_im, Analysis.IntegerInterval.Contains, Int.cast_zero, zero_div,
      le_refl, and_self]
  | succ n ih =>
    have hi := ih (a + 1)
    have he :
      (∑ j ∈ Finset.range (n + 1), (c (a + j) : ℂ) * v ^ (j + 1)) =
        v * (c a + ∑ j ∈ Finset.range n, (c (a + 1 + j) : ℂ) * v ^ (j + 1)) := by
      rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, add_comm]
      simp only [Nat.add_zero, zero_add, pow_one]
      congr 1
      · exact mul_comm _ _
      · apply Finset.sum_congr rfl
        intro j _
        rw [← Nat.add_assoc a j 1, Nat.add_right_comm a j 1, pow_succ v (j + 1)]
        ring
    rw [he]
    refine Analysis.roundedComplexProduct_contains hG hv ?_
    simp only [Analysis.complexIntervalContains, Complex.add_re, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im, zero_add]
    exact ⟨Analysis.IntegerInterval.add_contains (hb a) hi.1, hi.2⟩

/-- Cancelling the powers term by term expresses the full rational factor in
reciprocal coordinates. The equality holds at zero by the total inverse convention. -/
private theorem phase_recip_eq (s w : ℂ) (c : ℕ → ℝ) :
    (∑ j ∈ Finset.range 6, (c j : ℂ) * s ^ (5 - j)) / (w * s ^ 6) =
      w⁻¹ * ∑ j ∈ Finset.range 6, (c (0 + j) : ℂ) * s⁻¹ ^ (j + 1) := by
  rw [div_eq_mul_inv, mul_inv_rev, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have he : s ^ (5 - j) * (s ^ 6)⁻¹ = s⁻¹ ^ (j + 1) := by
    by_cases hs : s = 0
    · rw [hs, zero_pow (by decide : 6 ≠ 0), inv_zero, mul_zero, zero_pow (Nat.succ_ne_zero _)]
    have hp : s ^ 6 = s ^ (5 - j) * s ^ (j + 1) := by
      have hle : j ≤ 5 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [← pow_add, ← Nat.add_assoc, Nat.sub_add_cancel hle]
    rw [hp, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs), one_mul, inv_pow]
  rw [Nat.zero_add, ← he]
  ring

/-- Compose the reciprocal polynomial with the half-line inverse and the
normalization. This shared enclosure applies to both choices of pole and coefficients. -/
private theorem phase_recip_sound {G : ℤ} (hG : 0 < G)
    {U V : Analysis.IntegerInterval × Analysis.IntegerInterval} {s w : ℂ}
    (hu : Analysis.complexIntervalContains U.1 U.2 G w⁻¹)
    (hv : Analysis.complexIntervalContains V.1 V.2 G s⁻¹) {B : ℕ → Analysis.IntegerInterval}
    {c : ℕ → ℝ} (hb : ∀ j, (B j).Contains G (c j)) {K : Analysis.IntegerInterval} {k : ℝ}
    (hk : K.Contains G k) :
    let A :=
      Analysis.roundedComplexProduct G (K, ⟨0, 0⟩)
        (Analysis.roundedComplexProduct G U (recipHorner G V B 6 0))
    Analysis.complexIntervalContains A.1 A.2 G
      ((k : ℂ) * ((∑ j ∈ Finset.range 6, (c j : ℂ) * s ^ (5 - j)) / (w * s ^ 6))) := by
  rw [phase_recip_eq]
  exact
    Analysis.roundedComplexProduct_contains hG (real_box hk)
      (Analysis.roundedComplexProduct_contains hG hu (recip_horner_sound hG hv hb 6 0))

/-- At norm at most one quarter the fifth Taylor remainder is at most
1/61440. At the selected scale this costs at most 137 ticks per coordinate. -/
private theorem phase_five_error {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    ‖Complex.exp z - ∑ m ∈ Finset.range 5, z ^ m / (m.factorial : ℂ)‖ ≤ (1 / 61440 : ℝ) := by
  have hs : ‖z‖ / (5 + 1 : ℕ) ≤ 1 / 2 := by
    norm_num only
    linarith only [hz]
  have h := Complex.exp_bound' (n := 5) hs
  have hp := pow_le_pow_left₀ (norm_nonneg z) hz 5
  norm_num only [Nat.factorial] at h
  linarith only [h, hp]

/-- The two real coordinates of four Horner steps give the five-term polynomial.
Expand only this fixed identity, without substituting the endpoint data. -/
private theorem phase_five_poly (q : ℝ) :
    let z := ∑ m ∈ Finset.range 5, ((q : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)
    (z.re, z.im) = Analysis.realPhaseHorner q 4 0 := by
  simp only [Analysis.realPhaseHorner, Finset.sum_range_succ, Finset.sum_range_zero,
    ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.div_ofReal_im, pow_succ, pow_zero,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.zero_re,
    Complex.zero_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  norm_num only [Nat.factorial]
  apply Prod.ext <;> ring

/-- Use the short polynomial on the reduced argument, adding the proven
remainder to both coordinates before squaring. -/
private theorem phase_five_contains {G : ℤ} {X : Analysis.IntegerInterval} {q : ℝ} (hG : 0 < G)
    (hq : X.Contains G q) (hd : |q| ≤ 1 / 4) (he : (1 / 61440 : ℝ) ≤ (137 : ℝ) / G) :
    let H := Analysis.intervalPhaseHorner G X 4 0
    Analysis.complexIntervalContains (H.1.widen 137) (H.2.widen 137) G
      (Complex.exp ((q : ℂ) * Complex.I)) := by
  have hp := Analysis.intervalPhaseHorner_contains hG hq 4 0
  rw [← phase_five_poly] at hp
  have hn : ‖(q : ℂ) * Complex.I‖ ≤ 1 / 4 := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] using hd
  exact
    Analysis.complex_error_contains hp.1 hp.2
      ((phase_five_error hn).trans (by simpa only [Int.cast_ofNat] using he))

/-- Reduce an angle by k quarter turns and evaluate the center at one quarter
of the residual phase. Two outward squarings recover the full center. -/
private def shortRotation (G k : ℤ) (A P : Analysis.IntegerInterval) :
    Analysis.IntegerInterval × Analysis.IntegerInterval :=
  let X := Analysis.roundedConstant G (phaseCenter644 G k A P) (4 * G)
  let d := phaseError644 G k A P
  let H := Analysis.intervalPhaseHorner G X 4 0
  let B := Analysis.roundedPhaseDouble G (H.1.widen 137) (H.2.widen 137)
  let C := Analysis.roundedPhaseDouble G B.1 B.2
  Analysis.quarterRotate (C.1.widen d) (C.2.widen d) (phaseTurn644 k)

/-- If the interval contains x and the reduced center lies between −G and G,
the checked rotation encloses the exponential. Widen by the center error
after both squarings and use the residue modulo four for the final turn. -/
private theorem short_rotation_sound {G k : ℤ} (hG : 0 < G) {A P : Analysis.IntegerInterval} {x : ℝ}
    (hx : A.Contains G x) (hpi : P.Contains G Real.pi) (hc : |phaseCenter644 G k A P| ≤ G)
    (he : (1 / 61440 : ℝ) ≤ (137 : ℝ) / G) :
    Analysis.complexIntervalContains (shortRotation G k A P).1 (shortRotation G k A P).2 G
      (Complex.exp (Complex.I * (x : ℂ))) := by
  let c := phaseCenter644 G k A P
  let d := phaseError644 G k A P
  let q : ℝ := (c : ℝ) / (4 * (G : ℝ))
  have hX : (Analysis.roundedConstant G c (4 * G)).Contains G q := by
    have h :=
      Analysis.roundedConstant_contains (p := c) hG (mul_pos (by norm_num only : (0 : ℤ) < 4) hG)
    simpa only [q, Int.cast_mul, Int.cast_ofNat, Int.reduceMul] using h
  have hsmall : |q| ≤ 1 / 4 := phase_center_small hG (abs_le.mp hc).1 (abs_le.mp hc).2
  have h₂ :=
    Analysis.rounded_phase_double_contains hG
      (Analysis.rounded_phase_double_contains hG (phase_five_contains hG hX hsmall he))
  have heq : q + q + (q + q) = (c : ℝ) / G := by
    unfold q
    ring
  rw [heq] at h₂
  have hleft : c - d ≤ (Analysis.quarterRemainder G k A P).lower := sub_le_comm.mp (le_max_left _ _)
  have hright : (Analysis.quarterRemainder G k A P).upper ≤ c + d :=
    (sub_le_iff_le_add.mp (le_max_right _ _)).trans_eq (add_comm _ _)
  have hdist :=
    Analysis.interval_center_distance hG (Analysis.quarterRemainder_contains (k := k) hG hx hpi)
      hleft hright
  have hr := Analysis.phase_perturb_contains h₂ hdist
  have hj : k % 4 = ((phaseTurn644 k).val : ℤ) :=
    (Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (4 : ℤ) ≠ 0))).symm
  have hx' : x = (x - k * (Real.pi / 2)) + k * (Real.pi / 2) := (sub_add_cancel _ _).symm
  rw [mul_comm Complex.I, hx', Analysis.exp_quarter_turn]
  exact Analysis.quarterRotate_contains _ _ G _ k _ hj hr

/-- Compare both coordinates of a stored rectangle to their recomputed integer
endpoints. Equality lets each endpoint reuse the same checked pair. -/
private theorem phase_rectangle_eq {A B : Analysis.IntegerInterval × Analysis.IntegerInterval}
    (h :
      A.1.lower = B.1.lower ∧
        A.1.upper = B.1.upper ∧ A.2.lower = B.2.lower ∧ A.2.upper = B.2.upper) :
    A = B := by
  exact
    Prod.ext (congrArg₂ Analysis.IntegerInterval.mk h.1 h.2.1)
      (congrArg₂ Analysis.IntegerInterval.mk h.2.2.1 h.2.2.2)

end PseudoPrime.PrimeTestBounds.MillerRabin
