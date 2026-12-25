/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortLog
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortScan
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalIntegerTrace

/-! # Endpoint power tables from a common logarithm and two rotated amplitudes -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The integer center phase is computed once per base. Both endpoint
rotations multiply this same phase. -/
@[expose]
def shortSeedValue (m p : ℕ) (r : ℤ × ℤ) : ℤ × ℤ :=
  shortMul (shortCenter (shortIndex m (shortLog p).1)) r

/-- An accurate rotated amplitude is enough for a direct seed. The
logarithm and argument precision are guaranteed by the index computation. -/
theorem short_base_of_rotation {m p : ℕ} {t δ : ℝ} (he : t = m / 10 ^ 9) (hm : t ≤ 6000)
    (hp : 0 < p) (hu : p ≤ 1600) {r : ℤ × ℤ}
    (hr : ‖shortDecode r - (p : ℂ) ^ (-(↑(1 / 2 : ℝ) + ↑δ * Complex.I))‖ ≤ 1 / 2 ^ 48) :
    ShortBase t δ p (shortSeedValue m p r) := by
  rw [he] at hm ⊢
  obtain ⟨hx, hl⟩ := short_index_error hp hu hm
  exact ⟨_, r, hx, hl, hr, rfl⟩

/-- The rotated amplitude is independent of the center. The witness
also fixes the integer output by the deterministic phase computation. -/
def RotatedSeed (m p : ℕ) (δ : ℝ) (w : ℤ × ℤ) : Prop :=
  ∃ r : ℤ × ℤ,
    ‖shortDecode r - (p : ℂ) ^ (-(↑(1 / 2 : ℝ) + ↑δ * Complex.I))‖ ≤ 1 / 2 ^ 48 ∧
      w = shortSeedValue m p r

/-- Table rows are either direct rotated amplitudes or rounded products
with such a row. The center is measured in billionths. -/
def RotatedTable (m N : ℕ) (δ : ℝ) (f : ℕ → ℤ × ℤ) : Prop :=
  f 1 = (2 ^ 48, 0) ∧
    ∀ n,
      2 ≤ n →
        n ≤ N →
        RotatedSeed m n δ (f n) ∨
          ∃ p k : ℕ,
            2 ≤ p ∧ 0 < k ∧ n = p * k ∧ RotatedSeed m p δ (f p) ∧ f n = shortMul (f p) (f k)

/-- Each factor of a positive entry lies below the cutoff, so the same
angle bounds apply to direct and composite entries. -/
theorem rotated_table_sound {m N : ℕ} {t δ : ℝ} {f : ℕ → ℤ × ℤ} (he : t = m / 10 ^ 9)
    (hm : t ≤ 6000) (hu : N ≤ 1600) (h : RotatedTable m N δ f) : ShortTable t δ N f := by
  refine ⟨h.1, ?_⟩
  intro n hl hn
  rcases h.2 n hl hn with ⟨r, hr, hw⟩ | ⟨p, k, hp, hk, hpk, ⟨r, hr, hw⟩, hv⟩
  · left
    rw [hw]
    exact short_base_of_rotation he hm (lt_of_lt_of_le (by decide : 0 < 2) hl) (hn.trans hu) hr
  refine Or.inr ⟨p, k, hp, hk, hpk, ?_, hv⟩
  have hb : p ≤ 1600 := (Nat.le_mul_of_pos_right p hk).trans (hpk ▸ hn.trans hu)
  rw [hw]
  exact short_base_of_rotation he hm (lt_of_lt_of_le (by decide : 0 < 2) hp) hb hr

/-- Two rotation tables and the rational dot comparison certify a zero.
No logarithm approximation or correction term remains as a premise. -/
theorem zero_of_rotated_tables {r : ℚ} {m : ℕ} (he : (r : ℝ) = m / 10 ^ 9) {N : ℕ} {f g : ℕ → ℤ × ℤ}
    (hn : 128 ≤ N) (hm : N ≤ 1600) (hr : 14 ≤ (r : ℝ)) (hu : (r : ℝ) ≤ 5999)
    (ht : (r : ℝ) + 65 ≤ 4 * (N : ℝ)) (hf : RotatedTable m N (-(1 / 1000000)) f)
    (hg : RotatedTable m N (1 / 1000000) g)
    (hd :
      boxDot (shortOutput N f (shortCoefficient ((m : ℤ) - 1000) N))
          (shortOutput N g (shortCoefficient ((m : ℤ) + 1000) N)) (1 / 10 ^ 11 + 18 / 10 ^ 9) =
        true) :
    ∃ t ∈ Set.Ioo ((r : ℝ) - 1 / 1000000) ((r : ℝ) + 1 / 1000000),
      riemannZeta (↑(1 / 2 : ℝ) + ↑t * Complex.I) = 0 := by
  have hh : (r : ℝ) ≤ 6000 := hu.trans (by norm_num only)
  exact
    zero_of_short_tables (m := (m : ℤ)) (by rw [Int.cast_natCast, he]) hn hm hr hu ht
      (rotated_table_sound he hh hm hf) (rotated_table_sound he hh hm hg) hd

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
