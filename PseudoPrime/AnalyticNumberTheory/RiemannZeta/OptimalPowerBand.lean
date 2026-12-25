/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpPowers
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpStarts
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpStarts

/-! # Phase bands with reusable Taylor powers -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Given the mass bound and accurate starting data, one successful
power-based check certifies the full block of 4096 phase samples. -/
theorem chirp_block_of_powers {m : ℕ} {g : Fin m → ℝ} {u h : ℝ} {G t : ℕ} {p : Fin m → ChirpColumn}
    {c d : Fin 4096 → ℤ} (hm : m ≤ 5500) (hg : ∀ i, 14 ≤ g i)
    (hu : ∑ i, 2 / (g i - 0.000001) ≤ 7.428) (hs : ChirpStarts g u h p c d)
    (hc : (chirpFromPowers p c d).check G t = true) : ChirpBlock g u h G t := by
  have hw : ∑ i, ‖2 * phaseWave (g i) (u + 2048 * h)‖ ≤ 7.428 :=
    (Finset.sum_le_sum fun i _ ↦ wave_mass (hg i) _).trans hu
  have he :=
    chirp_inputs_of_powers p hm hw (fun i ↦ residual_of_digit (hs.size i) (hs.residual i)) hs.kernel
      hs.start hs.residual
  refine
    ⟨_, _, _, _, _, ⟨Analysis.shiftPack (2 * 2 ^ 80) c, 2 * 2 ^ 80⟩,
      ⟨Analysis.shiftPack (2 * 2 ^ 80) d, 2 * 2 ^ 80⟩, he, chirp_kernel_read he.cosBound,
      chirp_kernel_read he.sinBound, ?_⟩
  exact chirp_source_groups he hc

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
