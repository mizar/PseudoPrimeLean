/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpBlock

/-! # Transferring one transform band to a uniform phase estimate -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- One band uses K independent transform blocks with spacing 1/s.
All centers lie in certified zero boxes; the grid starts at a.
G scales the shared weights and t bounds exact samples in thousandths. -/
@[expose]
def ChirpBand (m K s G t : ℕ) (a M D : ℝ) : Prop :=
  ∃ g : Fin m → ℝ,
    PhaseBoxes g M D ∧ ∀ k < K, ChirpBlock g (a + (4096 * (k : ℝ)) * (1 / s)) (1 / s) G t

/-- Divide the global sample index by 4096. The quotient selects the
block and the remainder selects one of its exact phase samples. -/
private theorem chirp_node {m K G t : ℕ} {g : Fin m → ℝ} {a h : ℝ}
    (hb : ∀ k < K, ChirpBlock g (a + (4096 * (k : ℝ)) * h) h G t) (hG : 18000 ≤ G) (hU : G ≤ 21000)
    (ht : 16384 / (G : ℝ) + 0.100 ≤ t / 1000) (j : ℕ) (hj : j < 4096 * K) :
    |zeroHeadPhase g (a + j * h)| ≤ t / 1000 := by
  have hk : j / 4096 < K :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 4096)).mpr
      (by
        rw [mul_comm K]; exact hj)
  have he := phase_of_chirp_block (hb _ hk) hG hU ht ⟨j % 4096, Nat.mod_lt _ (by decide)⟩
  have hi : (↑(j % 4096) : ℝ) + 4096 * ↑(j / 4096) = j := by exact_mod_cast Nat.mod_add_div j 4096
  have ha : a + j * h = a + 4096 * (↑(j / 4096) : ℝ) * h + (↑(j % 4096) : ℝ) * h := by
    rw [← hi]
    ring
  rw [ha]
  exact he

/-- Interpolate the exact samples and transfer from centers to zeros.
No recurrence allowance is needed since the sample test already includes
the transform and Taylor errors. -/
theorem band_of_chirp {m K s G t : ℕ} {a b M D P : ℝ} (h : ChirpBand m K s G t a M D)
    (hG : 18000 ≤ G) (hU : G ≤ 21000) (ht' : 16384 / (G : ℝ) + 0.100 ≤ t / 1000) (N : ℕ)
    (hn : N < 4096 * K) (ha : 0 ≤ a) (hs : 0 < s) (hd : 0 ≤ D) (hb : b ≤ a + N * (1 / (s : ℝ)))
    (hp : (t : ℝ) / 1000 + D * (1 / (s : ℝ)) ^ 2 / 8 + 0.000001 * (b + 1) * 7.428 ≤ P) :
    ∃ g : Fin m → ℝ, BandData g a b M P D := by
  obtain ⟨g, hg, ht⟩ := h
  have hc : 2 * ∑ i, |g i| ≤ D := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hg.2.2.2.2.1
    rw [abs_of_nonneg (by linarith only [hg.1 i] : 0 ≤ g i)]
    linarith only
  apply band_of_phase_boxes hg ha hp
  intro v hv hv'
  exact
    phase_mesh_interpolate (one_div_pos.mpr (Nat.cast_pos.mpr hs)) hd hc
      (fun i hi ↦ chirp_node ht hG hU ht' i (hi.trans_lt hn)) ⟨hv, hv'.trans hb⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
