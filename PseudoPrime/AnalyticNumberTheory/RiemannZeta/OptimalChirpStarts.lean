/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpTranspose
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpBand
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpError

/-! # From integer starting amplitudes to a certified transform block -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Each paired amplitude is bounded by the reciprocal upper estimate
at the lower end of its zero box, uniformly in the log height. -/
private theorem wave_mass {r : ℝ} (hr : 14 ≤ r) (v : ℝ) :
    ‖2 * phaseWave r v‖ ≤ 2 / (r - 0.000001) := by
  have he : r ≤ ‖(↑(1 / 2 : ℝ) : ℂ) + r * Complex.I‖ := by
    have hu := Complex.abs_im_le_norm ((↑(1 / 2 : ℝ) : ℂ) + r * Complex.I)
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add,
      abs_of_nonneg (by linarith only [hr] : 0 ≤ r)] using hu
  rw [norm_mul, Complex.norm_ofNat, phaseWave, norm_div, Complex.norm_exp_ofReal_mul_I, ←
    mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_left zero_le_two (by linarith only [hr]) (by linarith only [he])

/-- A rounded residual of modulus at most 1.5708 leaves room for a unit
of approximation error before the Taylor bound 1.571 is reached. -/
private theorem residual_of_digit {d : ℤ} {z : ℂ} (hd : 10000 * |d| ≤ 15708 * 2 ^ 80)
    (he : ‖chirpDecode (0, d) - z‖ ≤ 1 / 2 ^ 80) : ‖z‖ ≤ 1.571 := by
  have hi : 10000 * |(d : ℝ)| ≤ 15708 * 2 ^ 80 := by exact_mod_cast hd
  have hu := norm_le_norm_sub_add z (chirpDecode (0, d))
  rw [norm_sub_rev] at hu
  have hn : ‖chirpDecode (0, d)‖ = |(d : ℝ)| / 2 ^ 80 := by
    simp only [chirpDecode, chirpValue, Int.cast_zero, zero_add, norm_div, norm_mul, Complex.norm_I,
      mul_one, norm_pow, Complex.norm_ofNat, ← Complex.ofReal_intCast, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hn] at hu
  norm_num only at hu he hi
  linarith only [hi, hu, he]

/-- Accuracy conditions for a block at origin u and spacing h. They involve
only the shared kernel and one initial pair and residual per column. No
individual Taylor terms, capacities, products or biases are assumed. -/
structure ChirpStarts {m : ℕ} (g : Fin m → ℝ) (u h : ℝ) (p : Fin m → ChirpColumn)
    (c d : Fin 4096 → ℤ) : Prop where
  /-- Binary approximation of the shared inverse chirp. -/
  kernel : ∀ i, ‖chirpValue (c i) (d i) - (meshChirp i.val)⁻¹‖ ≤ 1 / 2 ^ 80
  /-- Testable size bound on the signed residual integer. -/
  size : ∀ i, 10000 * |(p i).delta| ≤ 15708 * 2 ^ 80
  /-- The residual uses the correct frequency and spacing. -/
  residual : ∀ i, ‖chirpDecode (0, (p i).delta) - chirpResidual (g i) h (p i).freq‖ ≤ 1 / 2 ^ 80
  /-- The pre-rotated amplitude at the block midpoint is accurate to
  4651 binary units, allowing all preceding block rotations. -/
  start :
    ∀ i,
      ‖chirpDecode (p i).start - 2 * phaseWave (g i) (u + 2048 * h) * meshChirp (p i).freq.val‖ ≤
        4651 / 2 ^ 80

/-- Given the mass bound and accurate starting data, one successful
integer check certifies the full block of 4096 phase samples. -/
theorem chirp_block_of_source {m : ℕ} {g : Fin m → ℝ} {u h : ℝ} {G t : ℕ} {p : Fin m → ChirpColumn}
    {c d : Fin 4096 → ℤ} (hm : m ≤ 5500) (hg : ∀ i, 14 ≤ g i)
    (hu : ∑ i, 2 / (g i - 0.000001) ≤ 7.428) (hs : ChirpStarts g u h p c d)
    (hc : (chirpFromColumns p c d).check G t = true) : ChirpBlock g u h G t := by
  have hw : ∑ i, ‖2 * phaseWave (g i) (u + 2048 * h)‖ ≤ 7.428 :=
    (Finset.sum_le_sum fun i _ ↦ wave_mass (hg i) _).trans hu
  have he :=
    chirp_inputs_of_starts p hm hw (fun i ↦ residual_of_digit (hs.size i) (hs.residual i)) hs.kernel
      hs.start hs.residual
  refine
    ⟨_, _, _, _, _, ⟨Analysis.shiftPack (2 * 2 ^ 80) c, 2 * 2 ^ 80⟩,
      ⟨Analysis.shiftPack (2 * 2 ^ 80) d, 2 * 2 ^ 80⟩, he, chirp_kernel_read he.cosBound,
      chirp_kernel_read he.sinBound, ?_⟩
  exact chirp_source_groups he hc

/-- The paired starting amplitudes are individually bounded by eight
because their combined norm is at most 7.428. This lets the grouped
recurrence supply every word of the original transform source. -/
theorem ChirpStarts.bins {m : ℕ} {g : Fin m → ℝ} {u h : ℝ} {p : Fin m → ChirpColumn}
    {c d : Fin 4096 → ℤ} (hs : ChirpStarts g u h p c d) (hm : m ≤ 5500) (hg : ∀ i, 14 ≤ g i)
    (hu : ∑ i, 2 / (g i - 0.000001) ≤ 7.428) :
    chirpFromBins (columnBin p) c d = chirpFromColumns p c d := by
  refine
    chirp_bins_of_starts p c d hm ?_ (fun i ↦ residual_of_digit (hs.size i) (hs.residual i))
      hs.start hs.residual hs.size
  intro i
  have hw : ∑ i, ‖2 * phaseWave (g i) (u + 2048 * h)‖ ≤ 7.428 :=
    (Finset.sum_le_sum fun i _ ↦ wave_mass (hg i) _).trans hu
  have hi :=
    (Finset.single_le_sum (fun l _ ↦ norm_nonneg (2 * phaseWave (g l) (u + 2048 * h)))
          (Finset.mem_univ i)).trans
      hw
  exact hi.trans (by norm_num only)

/-- A grouped check accepts any ordering within each frequency provided
each index occurs exactly once in its prescribed bin. The lists stay
local to the block and are not part of the resulting phase estimate. -/
def GroupedCheck {m : ℕ} (p : Fin m → ChirpColumn) (c d : Fin 4096 → ℤ) (G t : ℕ) : Prop :=
  ∃ l : Fin 4096 → List (Fin m),
    (∀ k, (l k).Nodup) ∧
      (∀ k i, i ∈ l k ↔ (p i).freq = k) ∧
      (chirpFromBins (fun k ↦ columnFold ((l k).map fun i ↦ (p i).shifted)) c d).check G t = true

/-- A scan in original column order and a successful transform test
supply the grouped hypothesis without separate membership proofs. -/
theorem GroupedCheck.of_scan {m : ℕ} {p : Fin m → ChirpColumn} {c d : Fin 4096 → ℤ} {G t : ℕ}
    (l : Fin 4096 → List (Fin m)) (hs : frequencyCheck (fun i ↦ (p i).freq) l = true)
    (hc :
      (chirpFromBins (fun k ↦ columnFold ((l k).map fun i ↦ (p i).shifted)) c d).check G t = true) :
    GroupedCheck p c d G t := by
  obtain ⟨hn, he⟩ := frequency_check_sound hs
  exact ⟨l, hn, he, hc⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
