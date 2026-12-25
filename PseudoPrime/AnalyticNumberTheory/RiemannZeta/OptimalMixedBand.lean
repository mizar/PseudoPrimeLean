/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCachedRotations
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpRotation

/-! # Joining initial and rotated samples on a complete grid -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

variable {m : ℕ} {g : Fin m → ℝ} {a h : ℝ} {p : Fin m → ChirpColumn} {data : Fin m → ℕ}
  {b : BinPlan m} {G t : ℕ} {s : RotationState}

/-- Recover a block bound from the original grouped coefficient test.
This bounds the initial block using the unrotated amplitudes. -/
private theorem grouped_block (hm : m ≤ 5500) (hg : ∀ i, 14 ≤ g i)
    (hu : ∑ i, 2 / (g i - 0.000001) ≤ 7.428) (hp : ChirpStarts g a h p sharedCos sharedSin)
    (hc : GroupedCheck p sharedCos sharedSin G t) : ChirpBlock g a h G t := by
  obtain ⟨l, hn, he, hc⟩ := hc
  refine chirp_block_of_source hm hg hu hp ?_
  have hl := fun j ↦ column_fold_eq p j (l j) (hn j) (he j)
  simpa only [hl, hp.bins hm hg hu] using hc

/-- The initial block uses the starting columns and the checked bin layout.
Decoding the records gives the grouped sample estimate at index zero. -/
private theorem initial_block (hm : m ≤ 5500) (hg : ∀ i, 14 ≤ g i)
    (hu : ∑ i, 2 / (g i - 0.000001) ≤ 7.428) (hl : b.check data = true)
    (hs :
      ChirpSeeds g a h (fun i ↦ startColumn (data i)) (fun i ↦ startStep (data i)) sharedCos
        sharedSin)
    (h0 :
      binaryRecordCheck readInitial (recordRows b.rows fun i ↦ firstRecord (startColumn (data i)))
          b.padding G t =
        true) :
    ChirpBlock g (a + 4096 * (↑(0 : ℕ) : ℝ) * h) h G t := by
  obtain ⟨l, hf, hw⟩ := layout_of_scan hl
  have ht := hs.starts hg (k := 0) (by decide)
  apply grouped_block hm hg hu ht
  rw [binary_record_eq] at h0
  have hx (i : Fin m) := first_record_eq _ (hs.state_fits hg i (k := 0) (by decide))
  exact
    ht.row_check hm hg hu hf
      (hw.layout readInitial (fun i ↦ firstRecord (startColumn (data i)))
        (fun i ↦ (startColumn (data i)).shifted) hx)
      h0

/-- The initial block and all count rotations cover the K blocks of the band.
Split the index at zero to apply the corresponding bound at the given mesh. -/
theorem band_of_power_tail {K count r : ℕ} {M D : ℝ} (hm : m ≤ 5500) (hK : K ≤ 465)
    (he : K = count + 1) (hb : PhaseBoxes g M D)
    (hs :
      ChirpSeeds g a (1 / r) (fun i ↦ startColumn (data i)) (fun i ↦ startStep (data i)) sharedCos
        sharedSin)
    (hl : b.check data = true)
    (h0 :
      binaryRecordCheck readInitial (recordRows b.rows fun i ↦ firstRecord (startColumn (data i)))
          b.padding G t =
        true)
    (hr : s.Starts data b) (ht : PowerTail s s.powers b.padding G t count) :
    ChirpBand m K r G t a M D := by
  refine ⟨g, hb, fun j hj ↦ ?_⟩
  have hk := hj.le.trans hK
  cases j with
  | zero => exact initial_block hm hb.1 hb.2.2.2.2.2 hl hs h0
  | succ j =>
    rw [he] at hj
    exact hr.power_block hs hm hb.1 hb.2.2.2.2.2 hl rfl ht (Nat.lt_of_succ_lt_succ hj) hk

/-- The rational seed checks, the initial samples and a full rotation certificate
yield the band bound. Casting the mesh identifies the seeds at the real centers. -/
theorem power_band_of_checks {K count r : ℕ} {M D : ℝ} {x : Fin m → ℚ} {u : ℚ} (hm : m ≤ 5500)
    (hK : K ≤ 465) (he : K = count + 1) (hb : PhaseBoxes (fun i ↦ (x i : ℝ)) M D)
    (hs :
      ∀ i, seedColumnCheck (x i) u (1 / (r : ℚ)) (startColumn (data i)) (startStep (data i)) = true)
    (hl : b.check data = true)
    (h0 :
      binaryRecordCheck readInitial (recordRows b.rows fun i ↦ firstRecord (startColumn (data i)))
          b.padding G t =
        true)
    (hr : s.Starts data b) (ht : PowerTail s s.powers b.padding G t count) :
    ChirpBand m K r G t u M D := by
  have hu := chirp_seeds_of_checks (r := x) hb.1 shared_kernel_check hs
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at hu
  exact band_of_power_tail hm hK he hb hu hl h0 hr ht

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
