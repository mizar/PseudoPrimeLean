/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterEuler644

/-! # Three-character zero-mass bound for section 122 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For three characters whose real values sum to at least minus one at every
index and to three on the nonzero Mangoldt support of a finite prefix, four
times that prefix is bounded by the total refined Euler mass plus the three
signed Euler series. Nonnegative complementary terms and absolute convergence
justify retaining the full signed prefix. -/
theorem quarter_euler_prefix_644 {p q r : ℕ} (a : DirichletCharacter ℂ p)
    (b : DirichletCharacter ℂ q) (c : DirichletCharacter ℂ r) (s : Finset ℕ)
    (ht : ∀ n : ℕ, -1 ≤ (a n).re + (b n).re + (c n).re)
    (hp : ∀ n ∈ s, ArithmeticFunction.vonMangoldt n ≠ 0 → (a n).re + (b n).re + (c n).re = 3) :
    4 * (∑ n ∈ s, ArithmeticFunction.vonMangoldt n * quarterEulerWeight644 n) ≤
      ∑' n : ℕ,
        (ArithmeticFunction.vonMangoldt n * quarterEulerWeight644 n +
          ((a n).re * (ArithmeticFunction.vonMangoldt n * quarterEulerWeight644 n) +
            (b n).re * (ArithmeticFunction.vonMangoldt n * quarterEulerWeight644 n) +
            (c n).re * (ArithmeticFunction.vonMangoldt n * quarterEulerWeight644 n))) := by
  have hsA := quarter_signed_euler_summable_644 a
  have hsB := quarter_signed_euler_summable_644 b
  have hsC := quarter_signed_euler_summable_644 c
  have h :=
    (quarter_euler_weight_summable_644.add ((hsA.add hsB).add hsC)).sum_le_tsum s
      (fun n _ ↦ by
        have hw : 0 ≤ ArithmeticFunction.vonMangoldt n * quarterEulerWeight644 n :=
          mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))
            (quarter_euler_weight_nonneg_644_all n)
        have hsign := mul_le_mul_of_nonneg_right (ht n) hw
        nlinarith only [hsign])
  have he :
    (∑ n ∈ s,
        (ArithmeticFunction.vonMangoldt n * quarterEulerWeight644 n +
          ((a n).re * (ArithmeticFunction.vonMangoldt n * quarterEulerWeight644 n) +
            (b n).re * (ArithmeticFunction.vonMangoldt n * quarterEulerWeight644 n) +
            (c n).re * (ArithmeticFunction.vonMangoldt n * quarterEulerWeight644 n)))) =
      4 * (∑ n ∈ s, ArithmeticFunction.vonMangoldt n * quarterEulerWeight644 n) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hz : ArithmeticFunction.vonMangoldt n = 0
    · simp only [hz, zero_mul, add_zero, mul_zero]
    · have hsign :=
        congrArg (fun z : ℝ ↦ z * (ArithmeticFunction.vonMangoldt n * quarterEulerWeight644 n))
          (hp n hn hz)
      nlinarith only [hsign]
  rw [he] at h
  exact h

/-- For three characters satisfying the sign and prefix hypotheses, the
fourfold finite Euler prefix is bounded by the universal series and the three
separate signed series. Absolute convergence allows the combined sum to be
split. This form connects the prefix comparison to three zero-mass formulas. -/
theorem quarter_separate_euler_644 {p q r : ℕ} (a : DirichletCharacter ℂ p)
    (b : DirichletCharacter ℂ q) (c : DirichletCharacter ℂ r) (s : Finset ℕ)
    (ht : ∀ n : ℕ, -1 ≤ (a n).re + (b n).re + (c n).re)
    (hp : ∀ n ∈ s, ArithmeticFunction.vonMangoldt n ≠ 0 → (a n).re + (b n).re + (c n).re = 3) :
    4 * (∑ n ∈ s, ArithmeticFunction.vonMangoldt n * quarterEulerWeight644 n) ≤
      (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * quarterEulerWeight644 n) +
        (∑' n : ℕ, (a n).re * (ArithmeticFunction.vonMangoldt n * quarterEulerWeight644 n)) +
        (∑' n : ℕ, (b n).re * (ArithmeticFunction.vonMangoldt n * quarterEulerWeight644 n)) +
        (∑' n : ℕ, (c n).re * (ArithmeticFunction.vonMangoldt n * quarterEulerWeight644 n)) := by
  have h := quarter_euler_prefix_644 a b c s ht hp
  have hA := quarter_signed_euler_summable_644 a
  have hB := quarter_signed_euler_summable_644 b
  have hC := quarter_signed_euler_summable_644 c
  rw [Summable.tsum_add quarter_euler_weight_summable_644 ((hA.add hB).add hC),
    Summable.tsum_add (hA.add hB) hC, Summable.tsum_add hA hB] at h
  linarith only [h]

/-- The normalized sixth-pole mass of the zeros of the completed L-function
of a character. Multiplicities are included via the divisor, and the kernel
norm supplies the weight. This is the zero-side quantity used in the
three-character bound under the corresponding RH assumptions. -/
noncomputable def quarterMass644 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℝ :=
  ∑' ρ : ℂ,
    (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) *
      ‖quarterKernel644.function (Complex.I * ρ.im)‖

/-- The sixth-pole differential operator applied to the real Gamma
logarithmic derivative at distance `107/100`. It is the unscaled Gamma term in
the exact zero-mass formula and in the three-character comparison. -/
noncomputable def quarterGamma644 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℝ :=
  let G : ℝ → ℝ := fun u ↦ (logDeriv χ.gammaFactor (((1 / 2 : ℝ) + u : ℝ) : ℂ)).re
  3 * G (107 / 100) - (321 / 100 : ℝ) * deriv G (107 / 100) +
    (11449 / 10000 : ℝ) * deriv (deriv G) (107 / 100)

/-- The three signed Euler contributions equal three copies of the universal
Euler mass less a single sum weighted by the real trace deficit. -/
theorem quarter_trace_mass_644 {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (a : DirichletCharacter ℂ p) (b : DirichletCharacter ℂ q) (c : DirichletCharacter ℂ r)
    (hP : 2 ≤ p) (hQ : 2 ≤ q) (hR : 2 ≤ r)
    (hG : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hpA : a.IsPrimitive)
    (hpB : b.IsPrimitive) (hpC : c.IsPrimitive) (hnA : a ≠ 1) (hnB : b ≠ 1) (hnC : c ≠ 1) :
    let W := fun n : ℕ ↦ ArithmeticFunction.vonMangoldt n * quarterEulerWeight644 n
    quarterMass644 a + quarterMass644 b + quarterMass644 c =
      3 / 16 * (Real.log p + Real.log q + Real.log r) +
            (quarterGamma644 a + quarterGamma644 b + quarterGamma644 c) / 8 -
          3 * (∑' n, W n) +
        ∑' n : ℕ, (3 - ((a n).re + (b n).re + (c n).re)) * W n := by
  intro W
  have ha := quarter_zero_euler_644 hP (hG _ a hpA) hpA hnA (inv_ne_one.mpr hnA)
  have hb := quarter_zero_euler_644 hQ (hG _ b hpB) hpB hnB (inv_ne_one.mpr hnB)
  have hc := quarter_zero_euler_644 hR (hG _ c hpC) hpC hnC (inv_ne_one.mpr hnC)
  have hW : Summable W := quarter_euler_weight_summable_644
  have hA := quarter_signed_euler_summable_644 a
  have hB := quarter_signed_euler_summable_644 b
  have hC := quarter_signed_euler_summable_644 c
  have he :
    ∀ n : ℕ,
      (3 - ((a n).re + (b n).re + (c n).re)) * W n =
        3 * W n - (((a n).re * W n + (b n).re * W n) + (c n).re * W n) := by
    intro n
    ring
  simp_rw [he]
  rw [Summable.tsum_sub (hW.mul_left 3) ((hA.add hB).add hC), Summable.tsum_add (hA.add hB) hC,
    Summable.tsum_add hA hB, tsum_mul_left]
  dsimp only [W, quarterMass644, quarterGamma644] at ha hb hc ⊢
  linarith only [ha, hb, hc]

end PseudoPrime.PrimeTestBounds.MillerRabin
