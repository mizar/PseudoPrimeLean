/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpStarts
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpStarts
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPhaseMesh
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpError

/-! # Reusing a single verified rotation across adjacent transform blocks -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- After k rounded complex rotations by q, the starting amplitude is
in the original binary scale. The frequency and residual stay fixed. -/
def rotateColumn (p : ChirpColumn) (q : ℤ × ℤ) (k : ℕ) : ChirpColumn :=
  { p with start := (fun x ↦ chirpMulDiv x q 1)^[k] p.start }

/-- Exact paired amplitude at the center of block k, including the
quadratic factor from the frequency assignment. -/
noncomputable def blockAmplitude (r a h : ℝ) (f : Fin 4096) (k : ℕ) : ℂ :=
  2 * phaseWave r (a + 4096 * (k : ℝ) * h + 2048 * h) * meshChirp f.val

/-- One block step changes the argument by exactly 4096 times the
spacing, independently of the frequency correction. -/
private theorem block_step (r a h : ℝ) (f : Fin 4096) (k : ℕ) :
    blockAmplitude r a h f (k + 1) =
      blockAmplitude r a h f k * Complex.exp (↑(r * (4096 * h)) * Complex.I) := by
  have he :
    a + 4096 * (↑(k + 1 : ℕ) : ℝ) * h + 2048 * h =
      a + 4096 * (k : ℝ) * h + 2048 * h + 4096 * h := by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  rw [blockAmplitude, blockAmplitude, he, phase_wave_step]
  ring

/-- A zero ordinate at least fourteen gives the amplitude bound needed
for all rounded rotations, uniformly in the block number. -/
private theorem block_norm {r : ℝ} (hr : 14 ≤ r) (a h : ℝ) (f : Fin 4096) (k : ℕ) :
    ‖blockAmplitude r a h f k‖ ≤ 8 := by
  rw [blockAmplitude, norm_mul, norm_meshChirp, mul_one]
  refine (wave_mass hr _).trans ?_
  rw [div_le_iff₀ (by linarith only [hr] : 0 < r - 0.000001)]
  linarith only [hr]

/-- The rounded column recurrence is a multiplicative walk with
unit-modulus exact multiplier and one rounding per step. -/
private theorem block_walk {r : ℝ} (hr : 14 ≤ r) (a h : ℝ) (p : ChirpColumn) {q : ℤ × ℤ}
    (hq : ‖chirpDecode q - Complex.exp (↑(r * (4096 * h)) * Complex.I)‖ ≤ 1 / 2 ^ 80) (n : ℕ) :
    ChirpWalk (fun j ↦ chirpDecode (rotateColumn p q j).start) (blockAmplitude r a h p.freq) n 8
      1 := by
  refine ⟨fun j _ ↦ block_norm hr a h p.freq j, fun j _ ↦ ?_⟩
  refine ⟨_, _, (Complex.norm_exp_ofReal_mul_I _).le, hq, block_step r a h p.freq j, ?_⟩
  simpa only [rotateColumn, Function.iterate_succ_apply', Nat.cast_one, div_one] using
    chirp_mul_div_error (rotateColumn p q j).start q (Nat.succ_pos 0)

/-- One verified seed and multiplier certify the amplitude in every
block through 465, with no repeated transcendental evaluation. -/
theorem rotate_column_error {r a h : ℝ} (hr : 14 ≤ r) (p : ChirpColumn) {q : ℤ × ℤ}
    (hq : ‖chirpDecode q - Complex.exp (↑(r * (4096 * h)) * Complex.I)‖ ≤ 1 / 2 ^ 80)
    (hp :
      ‖chirpDecode p.start - 2 * phaseWave r (a + 2048 * h) * meshChirp p.freq.val‖ ≤ 1 / 2 ^ 80)
    {k : ℕ} (hk : k ≤ 465) :
    ‖chirpDecode (rotateColumn p q k).start - blockAmplitude r a h p.freq k‖ ≤ 4651 / 2 ^ 80 := by
  refine chirp_rotation_error hk (block_walk hr a h p hq k) ?_
  simpa only [rotateColumn, Function.iterate_zero_apply, blockAmplitude, Nat.cast_zero, mul_zero,
    zero_mul, add_zero] using hp

/-- Accuracy obligations shared by an entire band. The kernel and
residual use the original scale. The first amplitude and the multiplier
for one full block must each be accurate to one unit. -/
structure ChirpSeeds {m : ℕ} (g : Fin m → ℝ) (a h : ℝ) (p : Fin m → ChirpColumn) (q : Fin m → ℤ × ℤ)
    (c d : Fin 4096 → ℤ) : Prop where
  /-- Binary approximation of the common inverse chirp. -/
  kernel : ∀ i, ‖chirpValue (c i) (d i) - (meshChirp i.val)⁻¹‖ ≤ 1 / 2 ^ 80
  /-- Upper bound on the fixed residual integer. -/
  size : ∀ i, 10000 * |(p i).delta| ≤ 15708 * 2 ^ 80
  /-- Accuracy of the residual at the chosen frequency. -/
  residual : ∀ i, ‖chirpDecode (0, (p i).delta) - chirpResidual (g i) h (p i).freq‖ ≤ 1 / 2 ^ 80
  /-- Accuracy of the pre-rotated amplitude at the first midpoint. -/
  initial :
    ∀ i,
      ‖chirpDecode (p i).start - 2 * phaseWave (g i) (a + 2048 * h) * meshChirp (p i).freq.val‖ ≤
        1 / 2 ^ 80
  /-- Accuracy of the multiplier for a 4096-sample step. -/
  rotation : ∀ i, ‖chirpDecode (q i) - Complex.exp (↑(g i * (4096 * h)) * Complex.I)‖ ≤ 1 / 2 ^ 80

/-- Every block inherits the kernel and residual unchanged. The initial
amplitude for that block is obtained by rounded rotation alone. -/
theorem ChirpSeeds.starts {m : ℕ} {g : Fin m → ℝ} {a h : ℝ} {p : Fin m → ChirpColumn}
    {q : Fin m → ℤ × ℤ} {c d : Fin 4096 → ℤ} (hs : ChirpSeeds g a h p q c d) (hg : ∀ i, 14 ≤ g i)
    {k : ℕ} (hk : k ≤ 465) :
    ChirpStarts g (a + 4096 * (k : ℝ) * h) h (fun i ↦ rotateColumn (p i) (q i) k) c d := by
  refine ⟨hs.kernel, hs.size, hs.residual, fun i ↦ ?_⟩
  exact rotate_column_error (hg i) (p i) (hs.rotation i) (hs.initial i) hk

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
