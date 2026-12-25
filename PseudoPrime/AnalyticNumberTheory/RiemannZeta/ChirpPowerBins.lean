/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpPowerAxis
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpTranspose
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpTotals
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpSource

/-! # Frequency sums of two-product Taylor columns -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A nonnegative version of the radix sum, used only to identify
digits of the sum of the actual two-product words. -/
private def natPowers : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f 0 + 2 ^ 200 * natPowers n (fun j ↦ f (j + 1))

/-- Casting the natural radix sum recovers the signed polynomial. -/
private theorem nat_powers_cast (n : ℕ) (f : ℕ → ℕ) :
    (natPowers n f : ℤ) = powerPack n (fun j ↦ f j) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [natPowers, powerPack, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ih]

/-- The width bound lets us discard one degree at a time without a carry. -/
private theorem nat_powers_read {n : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < 2 ^ 200) {j : ℕ}
    (hj : j < n) : Analysis.meshDigit (natPowers n f) j = f j := by
  induction n generalizing f j with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ n ih =>
    have hl := hf 0 (Nat.succ_pos n)
    rw [natPowers]
    cases j with
    | zero =>
      rw [Analysis.meshDigit, show Analysis.meshRadix 0 = 1 by decide, Nat.div_one,
        show Analysis.meshRadix 1 = 2 ^ 200 by decide, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hl]
    | succ
      j =>
      rw [Nat.add_comm j 1, Analysis.mesh_digit_shift, Nat.add_comm 1 j,
        show Analysis.meshRadix 1 = 2 ^ 200 by decide,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 200), Nat.div_eq_of_lt hl, zero_add]
      exact ih (fun i hi ↦ hf (i + 1) (Nat.succ_lt_succ hi)) (Nat.lt_of_succ_lt_succ hj)

/-- Sum the signed polynomials before reading a degree. No size
conditions are used until the coefficients are converted to naturals. -/
private theorem sum_powers {m : ℕ} (s : Finset (Fin m)) (n : ℕ) (f : Fin m → ℕ → ℤ) :
    ∑ i ∈ s, powerPack n (f i) = powerPack n (fun j ↦ ∑ i ∈ s, f i j) := by
  induction n generalizing f with
  | zero => simp only [powerPack, Finset.sum_const_zero]
  | succ n ih =>
    simp only [powerPack, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ih (fun i j ↦ f i (j + 1))]

variable {m : ℕ} (p : Fin m → ChirpColumn) (s : Finset (Fin m))

/-- Each coefficient is represented with the same positive offset as
the other packed columns before the bin is rebased. -/
def PowerBounds : Prop :=
  ∀ i j,
    j < 11 →
      |((p i).powerCoeff j).1| ≤ (columnBias : ℤ) ∧ |((p i).powerCoeff j).2| ≤ (columnBias : ℤ)

/-- The field sum for a single degree and component before removing offsets. -/
private def powerSum (u : ℤ × ℤ → ℤ) (j : ℕ) : ℕ :=
  ∑ i ∈ s, (u ((p i).powerCoeff j) + columnBias).toNat

/-- Both sums fit, even if all columns contribute at the same frequency. -/
private theorem power_sums_lt (hm : m ≤ 5500) (hb : PowerBounds p) (j : ℕ) (hj : j < 11) :
    powerSum p s Prod.fst j < 2 ^ 100 ∧ powerSum p s Prod.snd j < 2 ^ 100 := by
  exact ⟨component_lt s hm _ (fun i ↦ (hb i j hj).1), component_lt s hm _ (fun i ↦ (hb i j hj).2)⟩

/-- A digit sum agrees with the two sums of natural shifted components.
The component bounds make both natural conversions exact. -/
private theorem pair_total_eq (hb : PowerBounds p) (j : ℕ) (hj : j < 11) :
    ∑ i ∈ s, powerPair ((p i).powerCoeff j) =
      (↑(powerSum p s Prod.fst j + 2 ^ 100 * powerSum p s Prod.snd j : ℕ) : ℤ) := by
  rw [powerSum, powerSum, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hx, hy⟩ := hb i j hj
  rw [powerPair, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Int.toNat_of_nonneg (neg_le_iff_add_nonneg.mp (abs_le.mp hx).1),
    Int.toNat_of_nonneg (neg_le_iff_add_nonneg.mp (abs_le.mp hy).1)]
  rfl

/-- The natural sum of all packed products reads back as the two signed
channel sums at any requested degree below eleven. -/
theorem power_total_read (hm : m ≤ 5500) (hb : PowerBounds p)
    (he : ∀ i, ((p i).powerTerms : ℤ) = powerPack 11 (fun j ↦ powerPair ((p i).powerCoeff j)))
    (j : ℕ) (hj : j < 11) :
    (ColumnTotal.mk (∑ i ∈ s, (p i).powerTerms) s.card).read j =
      (∑ i ∈ s, ((p i).powerCoeff j).1, ∑ i ∈ s, ((p i).powerCoeff j).2) := by
  let f := fun k ↦ powerSum p s Prod.fst k + 2 ^ 100 * powerSum p s Prod.snd k
  have hf (k : ℕ) (hk : k < 11) : f k < 2 ^ 200 := by
    obtain ⟨hx, hy⟩ := power_sums_lt p s hm hb k hk
    unfold f
    linarith only [hx, hy]
  have hw : ∑ i ∈ s, (p i).powerTerms = natPowers 11 f := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_sum, nat_powers_cast]
    simp only [he]
    rw [sum_powers s 11 (fun i k ↦ powerPair ((p i).powerCoeff k))]
    exact power_pack_congr (pair_total_eq p s hb)
  have hl := (power_sums_lt p s hm hb j hj).1
  simp only [ColumnTotal.read, hw, nat_powers_read hf hj, f, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hl, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 100), Nat.div_eq_of_lt hl,
    zero_add]
  exact Prod.ext (remove_bias s _ (fun i ↦ (hb i j hj).1)) (remove_bias s _ (fun i ↦ (hb i j hj).2))

/-- Aggregate the computed two-product words at a frequency and retain
the count needed to subtract the original shift when reading a pair. -/
def powerBin (k : Fin 4096) : ColumnTotal :=
  let ids := Finset.univ.filter fun i ↦ (p i).freq = k
  ⟨∑ i ∈ ids, (p i).powerTerms, ids.card⟩

/-- The reusable words give the signed channels of the analytic input
theorem. No initial-value table is needed beyond the column hypotheses. -/
theorem power_bin_read {w z : Fin m → ℂ} (hm : m ≤ 5500) (hw : ∀ i, ‖w i‖ ≤ 8)
    (hz : ∀ i, ‖z i‖ ≤ 1.571)
    (hp : ∀ i, ‖chirpDecode (p i).start - w i * meshChirp (p i).freq.val‖ ≤ 4651 / 2 ^ 80)
    (hr : ∀ i, ‖chirpDecode (0, (p i).delta) - z i‖ ≤ 1 / 2 ^ 80) (j : ℕ) (hj : j < 11)
    (k : Fin 4096) :
    (powerBin p k).read j =
      (chirpPowerChannel p Prod.fst j k, chirpPowerChannel p Prod.snd j k) := by
  have hb : PowerBounds p := fun i ↦ power_coeff_bounds (p i) (hw i) (hz i) (hp i) (hr i)
  have he := fun i ↦ power_terms_eq (p i) (hw i) (hz i) (hp i) (hr i)
  simp only [powerBin, power_total_read p _ hm hb he j hj]
  simp only [Finset.sum_filter, chirpPowerChannel, chirpIntBins]

/-- Replacing the analytic channel formulas by two products per column
preserves all 24 transform words and hence all output tests. -/
theorem power_bins_eq (c d : Fin 4096 → ℤ) {w z : Fin m → ℂ} (hm : m ≤ 5500) (hw : ∀ i, ‖w i‖ ≤ 8)
    (hz : ∀ i, ‖z i‖ ≤ 1.571)
    (hp : ∀ i, ‖chirpDecode (p i).start - w i * meshChirp (p i).freq.val‖ ≤ 4651 / 2 ^ 80)
    (hr : ∀ i, ‖chirpDecode (0, (p i).delta) - z i‖ ≤ 1 / 2 ^ 80) :
    chirpFromBins (powerBin p) c d = chirpFromPowers p c d := by
  unfold chirpFromBins chirpFromPowers chirpSource
  refine congrArg (ChirpSource.mk _ _) (List.map_congr_left fun i _ ↦ ?_)
  have hj : 10 - i < 11 := Nat.lt_succ_of_le (Nat.sub_le _ _)
  simp only [power_bin_read p hm hw hz hp hr _ hj]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
