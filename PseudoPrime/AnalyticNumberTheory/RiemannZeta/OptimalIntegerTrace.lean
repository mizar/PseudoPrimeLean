/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortMul
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortTrace
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortTrace
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortCenter
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSeedPhase

/-! # Integer endpoint traces for short zero boxes -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A seed uses an angle index and an amplitude with endpoint offset.
Only the log and amplitude bounds remain analytic. -/
def ShortBase (t δ : ℝ) (n : ℕ) (w : ℤ × ℤ) : Prop :=
  ∃ (x : ℕ) (r : ℤ × ℤ),
    (x : ℝ) / 10 ^ 24 ≤ 60000 ∧
      |t * Real.log n - (x : ℝ) / 10 ^ 24| ≤ 1 / 2 ^ 48 ∧
      ‖shortDecode r - (n : ℂ) ^ (-(↑(1 / 2 : ℝ) + ↑δ * Complex.I))‖ ≤ 1 / 2 ^ 48 ∧
      w = shortMul (shortCenter x) r

/-- The computed integer product supplies the rounding hypothesis. -/
private theorem base_seed {t δ : ℝ} {n : ℕ} {w : ℤ × ℤ} (h : ShortBase t δ n w) :
    ShortSeed t δ n (shortDecode w) := by
  obtain ⟨x, r, hx, ht, hr, rfl⟩ := h
  exact ⟨x, shortDecode r, hx, ht, hr, short_mul_error _ _⟩

/-- The factorization must start at one and use either direct seeds or
a rounded product with a seed of base at least two. -/
def ShortTable (t δ : ℝ) (N : ℕ) (f : ℕ → ℤ × ℤ) : Prop :=
  f 1 = (2 ^ 48, 0) ∧
    ∀ n,
      2 ≤ n →
        n ≤ N →
        ShortBase t δ n (f n) ∨
          ∃ p m : ℕ, 2 ≤ p ∧ 0 < m ∧ n = p * m ∧ ShortBase t δ p (f p) ∧ f n = shortMul (f p) (f m)

/-- The integer recurrence implies the factorization certificate. -/
theorem short_table_factors {t δ : ℝ} {N : ℕ} {f : ℕ → ℤ × ℤ} (h : ShortTable t δ N f) :
    ShortFactors (↑(1 / 2 : ℝ) + ↑(t + δ) * Complex.I) N (fun n => shortDecode (f n)) := by
  apply short_seed_factors (by rw [h.1, short_one])
  intro n hl hu
  rcases h.2 n hl hu with hs | ⟨p, m, hp, hm, he, hb, hw⟩
  · exact Or.inl (base_seed hs)
  refine Or.inr ⟨p, m, hp, hm, he, base_seed hb, ?_⟩
  rw [hw]
  exact short_mul_error _ _

/-- Integer data for the correction. Ratios, weights and the pole are
checked against their exact values. Products and sums use integer equalities. -/
structure ShortWeights (s : ℂ) (N : ℕ) (v u : ℕ → ℤ × ℤ) (z d : ℤ × ℤ) : Prop where
  /-- Initial product. -/
  start : v 0 = (2 ^ 48, 0)
  /-- Rounded ratio and updated product. -/
  step :
    ∀ (k : ℕ),
      k < 63 →
        ∃ y : ℤ × ℤ,
          ‖shortDecode y - (s + k) / (4 * (N : ℂ))‖ ≤ 1 / 2 ^ 48 ∧ v (k + 1) = shortMul (v k) y
  /-- Each weighted term uses the corresponding odd product. -/
  weight :
    ∀ j < 32,
      ∃ y : ℤ × ℤ,
        ‖shortDecode y - (emScaledBern j : ℂ)‖ ≤ 1 / 2 ^ 48 ∧ u j = shortMul (v (2 * j + 1)) y
  /-- Rounded pole together with the half endpoint. -/
  pole : ‖shortDecode z - (1 / 2 + (N : ℂ) / (s - 1))‖ ≤ 1 / 2 ^ 48
  /-- Exact sum of the integer pairs. -/
  total : d = z + ∑ j ∈ Finset.range 32, u j

/-- The integer operations realize the error bounds of the analytic trace. -/
theorem short_weights_trace {s : ℂ} {N : ℕ} {v u : ℕ → ℤ × ℤ} {z d : ℤ × ℤ}
    (h : ShortWeights s N v u z d) :
    ShortCorrections s N (fun k => shortDecode (v k)) (fun j => shortDecode (u j)) (shortDecode z)
      (shortDecode d) := by
  refine ⟨by rw [h.start, short_one], ?_, ?_, h.pole, by rw [h.total, short_add_sum]⟩
  · intro k hk
    obtain ⟨y, hy, hw⟩ := h.step k hk
    exact
      ⟨shortDecode y, hy, by
        rw [hw]; exact short_mul_error _ _⟩
  · intro j hj
    obtain ⟨y, hy, hw⟩ := h.weight j hj
    exact
      ⟨shortDecode y, hy, by
        rw [hw]; exact short_mul_error _ _⟩

/-- The final pair contains the rounded endpoint and the ordinary powers.
The rational conversion happens once after all integer arithmetic. -/
@[expose]
def shortOutput (N : ℕ) (f : ℕ → ℤ × ℤ) (d : ℤ × ℤ) : ℚ × ℚ :=
  Analysis.gridPair (2 ^ 48) (shortMul d (f N) + ∑ j ∈ Finset.Icc 1 (N - 1), f j)

/-- A factor table and normalized coefficient data supply the complete
trace at one endpoint, including the terminal rounding and the sum. -/
theorem short_integer_trace {t δ : ℝ} {N : ℕ} {f v u : ℕ → ℤ × ℤ} {z d : ℤ × ℤ}
    (hf : ShortTable t δ N f) (hc : ShortWeights (↑(1 / 2 : ℝ) + ↑(t + δ) * Complex.I) N v u z d) :
    ShortTrace N (t + δ) (shortOutput N f d) := by
  refine
    ⟨_, _, _, _, _, shortDecode (shortMul d (f N)), short_table_factors hf, short_weights_trace hc,
      short_mul_error _ _, ?_⟩
  exact (short_add_sum (shortMul d (f N)) f (Finset.Icc 1 (N - 1))).trans (add_comm _ _)

/-- The two integer outputs for offsets of opposite signs certify the
same open zero interval as the analytic endpoint test. -/
theorem zero_of_integer_traces {r : ℚ} {N : ℕ} {f v u g a b : ℕ → ℤ × ℤ} {z d y e : ℤ × ℤ}
    (hn : 128 ≤ N) (hm : N ≤ 1600) (hr : 14 ≤ (r : ℝ)) (hu : (r : ℝ) ≤ 5999)
    (ht : (r : ℝ) + 65 ≤ 4 * (N : ℝ)) (hf : ShortTable r (-(1 / 1000000)) N f)
    (hc : ShortWeights (↑(1 / 2 : ℝ) + ↑((r : ℝ) + -(1 / 1000000)) * Complex.I) N v u z d)
    (hg : ShortTable r (1 / 1000000) N g)
    (hk : ShortWeights (↑(1 / 2 : ℝ) + ↑((r : ℝ) + 1 / 1000000) * Complex.I) N a b y e)
    (hd : boxDot (shortOutput N f d) (shortOutput N g e) (1 / 10 ^ 11 + 18 / 10 ^ 9) = true) :
    ∃ t ∈ Set.Ioo ((r : ℝ) - 1 / 1000000) ((r : ℝ) + 1 / 1000000),
      riemannZeta (↑(1 / 2 : ℝ) + ↑t * Complex.I) = 0 := by
  apply zero_of_short_traces hn hm hr hu ht _ (short_integer_trace hg hk) hd
  rw [sub_eq_add_neg]
  exact short_integer_trace hf hc

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
