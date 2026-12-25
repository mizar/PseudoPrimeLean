/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPowerRows
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRollingRows
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReducedRun
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpRotation

/-! # Sharing a table of powers across all rotations -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

variable {m : ℕ} {g : Fin m → ℝ} {a h : ℝ} {p : Fin m → ChirpColumn} {q : Fin m → ℤ × ℤ}
  {c d : Fin 4096 → ℤ} {k G t : ℕ}

/-- Subtraction after decoding a translated field is exact whenever the
signed input fits the common bias. -/
private theorem unshift_eq {x : ℤ} (hx : |x| ≤ (columnBias : ℤ)) :
    unshiftPower (x + columnBias).toNat = x := by
  rw [unshiftPower, Int.toNat_of_nonneg (neg_le_iff_add_nonneg.mp (abs_le.mp hx).1),
    show (2 : ℤ) ^ 85 = columnBias by decide, add_sub_cancel_right]

/-- The raw high part of the record is the translated residual. This
formula is independent of the rotation index. -/
private theorem record_power_eq (hs : ChirpSeeds g a h p q c d) (hg : ∀ i, 14 ≤ g i) (i : Fin m)
    (hk : k ≤ 465) :
    recordPower (stepRecord (rotateColumn (p i) (q i) k) (q i)) = powerWord (p i).delta := by
  have hx : |(p i).delta| ≤ (columnBias : ℤ) := by
    rw [show (columnBias : ℤ) = 2 ^ 85 by decide]
    linarith only [hs.size i]
  have he := step_record_eq _ _ (hs.state_fits hg i hk) (hs.multiplier_fits i)
  change powerWord (unshiftPower (readRotation _).2.2) = _
  rw [he]
  exact congrArg powerWord (unshift_eq hx)

/-- A verified rotation followed by two scalar products computes the
eleven degree pairs for the next column, using the original residual. -/
private theorem rotated_products_eq (hs : ChirpSeeds g a h p q c d) (hg : ∀ i, 14 ≤ g i) (i : Fin m)
    (hk : k + 1 ≤ 465) :
    let v := stepRecord (rotateColumn (p i) (q i) k) (q i)
    rotatedProducts v (recordPower v) = (rotateColumn (p i) (q i) (k + 1)).powerTerms := by
  have hk' := Nat.le_of_succ_le hk
  have ht := hs.state_fits hg i hk
  dsimp only
  rw [record_power_eq hs hg i hk', rotatedProducts,
    step_record_eq _ _ (hs.state_fits hg i hk') (hs.multiplier_fits i), hs.step_eq hg i hk]
  simp only [ChirpColumn.shifted, unshift_eq ht.1, unshift_eq ht.2]
  rfl

variable {data : Fin m → ℕ} {b : BinPlan m} {s : RotationState} {cs : List (List (List ℤ))}

/-- When the current records are the prescribed rotations, mapping
recordPower gives a table depending only on the original data. -/
private theorem rolling_powers
    (hs : ChirpSeeds g a h (fun i ↦ startColumn (data i)) (fun i ↦ startStep (data i)) c d)
    (hg : ∀ i, 14 ≤ g i) (hk : k ≤ 465) (hr : rollingRows data b k = s.rows) :
    s.powers =
      b.rows.map (List.map (List.map (fun i ↦ powerWord (startColumn (data i)).delta))) := by
  rw [RotationState.powers, ← hr, rolling_rows_eq hs hg b hk]
  have he := fun i ↦ record_power_eq hs hg i hk
  simp only [recordRows, List.map_map, List.map_comp_map]
  exact congrArg (fun f ↦ b.rows.map (List.map (List.map f))) (funext he)

/-- For the actual scalar powers, the fast output test is the signed check of
the same 4096 samples. Replacing the packed products and the kernel words gives
the input to the analytic estimate for this block. -/
private theorem reduced_check_sound {n : ℕ} (hp : cs = s.powers)
    (hc : s.reducedCheck cs n G t = true) :
    (sourceFromRows (packedPowerRows (fun v ↦ rotatedProducts v (recordPower v)) s.rows) n
            (Analysis.shiftPack (2 * 2 ^ 80) sharedCos)
            (Analysis.shiftPack (2 * 2 ^ 80) sharedSin)).check
        G t =
      true := by
  rw [RotationState.reducedCheck, ChirpSource.natural_check_eq, chirp_row_source_eq,
    RotationState.direct_sums_eq] at hc
  have ho := ChirpSource.window_of_pair hc
  rw [paired_source_eq, natural_sums_eq, hp, power_sums_eq, ChirpSource.window_check_eq,
    real_word_eq, imag_word_eq, kernel_word_eq, kernel_word_eq] at ho
  exact ho

/-- At a certified snapshot the transition and the checked table
give all 4096 phase bounds of the next absolute block. -/
theorem power_block_step
    (hs :
      ChirpSeeds g a h (fun i ↦ startColumn (data i)) (fun i ↦ startStep (data i)) sharedCos
        sharedSin)
    (hm : m ≤ 5500) (hg : ∀ i, 14 ≤ g i) (hu : ∑ i, 2 / (g i - 0.000001) ≤ 7.428)
    (hl : b.check data = true) (hk : k + 1 ≤ 465) (hr : rollingRows data b k = s.rows)
    (hp : cs = s.powers) (hc : s.reducedCheck cs b.padding G t = true) :
    ChirpBlock g (a + 4096 * (↑(k + 1 : ℕ) : ℝ) * h) h G t := by
  obtain ⟨l, hf, hw⟩ := layout_of_scan hl
  have ho := reduced_check_sound hp hc
  rw [← hr, rolling_rows_eq hs hg b (Nat.le_of_succ_le hk)] at ho
  refine
    chirp_block_of_power_rows (v := fun v ↦ rotatedProducts v (recordPower v)) (a := fun i ↦
      stepRecord (rotateColumn (startColumn (data i)) (startStep (data i)) k) (startStep (data i)))
      hm hg hu (hs.starts hg hk) hw ?_ ?_ ho
  · exact hf
  · exact fun i ↦ rotated_products_eq hs hg i hk

/-- For a verified initial state, a tail check bounds every positive block in range.
All iterates have the same residuals, so they share the initial scalar powers. -/
theorem RotationState.Starts.power_block {count : ℕ} (hr : s.Starts data b)
    (hs :
      ChirpSeeds g a h (fun i ↦ startColumn (data i)) (fun i ↦ startStep (data i)) sharedCos
        sharedSin)
    (hm : m ≤ 5500) (hg : ∀ i, 14 ≤ g i) (hu : ∑ i, 2 / (g i - 0.000001) ≤ 7.428)
    (hl : b.check data = true) (hp : cs = s.powers) (ht : PowerTail s cs b.padding G t count)
    {j : ℕ} (hj : j < count) (hk : j + 1 ≤ 465) :
    ChirpBlock g (a + 4096 * (↑(j + 1 : ℕ) : ℝ) * h) h G t := by
  have hi := rolling_powers hs hg (k := 0) (s := s) (Nat.zero_le _) hr
  have hj' :=
    rolling_powers hs hg (Nat.le_of_succ_le hk) (s := ⟨advanceRows^[j] s.rows⟩) (hr.rows_iterate j)
  exact
    power_block_step hs hm hg hu hl hk (hr.rows_iterate j) (hp.trans (hi.trans hj'.symm)) (ht j hj)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
