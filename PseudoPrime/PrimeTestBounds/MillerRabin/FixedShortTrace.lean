/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortDirectMass
import all PseudoPrime.PrimeTestBounds.MillerRabin.CompactPairBound

/-! # Signed comparison for one or several even characters -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The full coefficient of the character trace in the compact explicit
formula. Its sign comes from the test, including beyond the direct prefix. -/
noncomputable def traceWeight (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  2 * (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * f (Real.log m)

/-- Guaranteed mass for multiplier r and covered prime bases through X.
Sum all indices below N, including the worst endpoint for uncovered powers. -/
noncomputable def traceMass (r X : ℝ) (f : ℝ → ℝ) (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.range N, directTrace r X m.minFac (traceWeight f m)

/-- The multiplier three comparison is exactly the signed pair estimate. -/
theorem trace_mass_three (X : ℝ) (f : ℝ → ℝ) (N : ℕ) :
    traceMass 3 X f N = signedPairMass f X N := by rfl

private theorem trace_zero (r X : ℝ) (f : ℝ → ℝ) {m : ℕ} (hm : ¬IsPrimePow m) :
    directTrace r X m.minFac (traceWeight f m) = 0 := by
  have hz := not_ne_iff.mp (mt ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hm)
  simp only [traceWeight, directTrace, hz, zero_div, mul_zero, zero_mul, neg_zero, min_self,
    ite_self]

private theorem trace_power (r X : ℝ) (f : ℝ → ℝ) {p e : ℕ} (h : DirectPair p e) :
    directTrace r X (p ^ e).minFac (traceWeight f (p ^ e)) =
      directWeight p e * directTrace r X p (f (e * Real.log p)) := by
  rw [traceWeight, h.1.pow_minFac h.2.1.ne', ArithmeticFunction.vonMangoldt_apply_pow h.2.1.ne',
    ArithmeticFunction.vonMangoldt_apply_prime h.1, Nat.cast_pow, Real.log_pow]
  simpa only [directWeight, Nat.cast_pow] using
    direct_trace_scale r X p (direct_weight_nonneg p e) (f (e * Real.log p))

/-- For either multiplier the certified enumeration recovers the entire
direct prefix. Remove only the vanishing non-prime-power summands. -/
theorem trace_prefix (r X : ℝ) (f : ℝ → ℝ) : traceMass r X f 179872 = directMass r X f := by
  let g (m : ℕ) := directTrace r X m.minFac (traceWeight f m)
  trans ∑ m ∈ Finset.range 179872 with IsPrimePow m, g m
  · symm
    apply Finset.sum_subset (Finset.filter_subset IsPrimePow _)
    intro m hm h
    exact trace_zero r X f (fun hp ↦ h (Finset.mem_filter.mpr ⟨hm, hp⟩))
  · rw [direct_sum_eq, directMass]
    exact direct_pairs_eq _ _ (fun _ _ h ↦ trace_power r X f h)

/-- Bound the signed mass by a trace sum. The scaled trace T is between
minus one and r and equals r on prime powers whose base is covered.
The sign of each weight determines which endpoint gives the lower bound. -/
theorem trace_mass_le {r X : ℝ} (f : ℝ → ℝ) (N : ℕ) (T : ℕ → ℝ) (hb : ∀ m, -1 ≤ T m ∧ T m ≤ r)
    (ho : ∀ m : ℕ, IsPrimePow m → (m.minFac : ℝ) ≤ X → T m = r) :
    traceMass r X f N ≤ ∑ m ∈ Finset.range N, traceWeight f m * T m := by
  apply Finset.sum_le_sum
  intro m _
  by_cases hm : IsPrimePow m
  · unfold directTrace
    split
    · next h => rw [ho m hm h, mul_comm]
    · rcases le_total 0 (traceWeight f m) with h | h
      · exact
          (min_le_right _ _).trans
            (by simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left (hb m).1 h)
      · exact
          (min_le_left _ _).trans
            (by
              rw [mul_comm r]; exact mul_le_mul_of_nonpos_left (hb m).2 h)
  · rw [trace_zero r X f hm, traceWeight,
      not_ne_iff.mp (mt ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hm), zero_div, mul_zero,
      zero_mul, zero_mul]

/-- A normalized compact test for the character comparisons. The support
ends before the logarithm of N. Evenness, continuity and compact support
permit the explicit formula, while decay and positivity control its zeros. -/
def ShortTest (f : ℝ → ℝ) (N : ℕ) : Prop :=
  Function.Even f ∧
    Continuous f ∧
    HasCompactSupport f ∧
    f 0 = 1 ∧
    (∀ m : ℕ, N ≤ m → f (Real.log m) = 0) ∧
    ∃ R K : ℝ,
      (∀ x, R < |x| → f x = 0) ∧
        0 ≤ K ∧
        (∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2)) ∧
        (∀ t, 0 ≤ (splineAngularFourier f t).re)

/-- Under GRH, a primitive even nonprincipal character contributes at
most its log conductor plus the gamma term. Truncate the explicit formula
after the support and use the common signed weights. -/
theorem ShortTest.arith_le {f : ℝ → ℝ} {N d : ℕ} [NeZero d] (hf : ShortTest f N)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hp : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) :
    ∑ m ∈ Finset.range N, traceWeight f m * (χ m).re ≤ Real.log d + compactEvenGamma f := by
  obtain ⟨heven, hc, hs, h0, ht, R, K, hR, hK, hF, hpos⟩ := hf
  have h := compact_char_arith_le hd hg hp hne he heven hc hs hR hK hF hpos
  rw [spline_dirichlet_arithmetic_re χ hR, h0, mul_one,
    tsum_eq_sum (s := Finset.range N)
      (fun m hm ↦ by
        rw [ht m (Nat.le_of_not_gt fun h ↦ hm (Finset.mem_range.mpr h)), mul_zero, mul_zero]),
    Finset.mul_sum] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl ?_) h
  intro m _
  unfold traceWeight
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
