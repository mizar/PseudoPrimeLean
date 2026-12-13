/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterBridgeBoundary663
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianFirstCutoff
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK137Psi

/-! # Gaussian boundary estimates from signed psi bounds -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem k137_scaled_square_mem {s a b L : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a)
    (hL : L ∈ Set.Icc a b) : (s * L / 2) ^ 2 ∈ Set.Icc ((s * a / 2) ^ 2) ((s * b / 2) ^ 2) := by
  have h₁ : s * a / 2 ≤ s * L / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL.1 hs) (by norm_num only)
  have h₂ : s * L / 2 ≤ s * b / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL.2 hs) (by norm_num only)
  have h₀ : 0 ≤ s * a / 2 := div_nonneg (mul_nonneg hs ha) (by norm_num only)
  exact ⟨pow_le_pow_left₀ h₀ h₁ 2, pow_le_pow_left₀ (h₀.trans h₁) h₂ 2⟩

/-- Transfer the signed second-cell Chebyshev estimate to its Abel boundary. -/
theorem gaussian_second_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (1327 / 2) 664) :
    let y := (1000328278743 / 1000000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.070 := by
  intro y
  have hsq :=
    k137_scaled_square_mem (s := 1000328278743 / 1000000000000) (by norm_num only)
      (by norm_num only) hL
  have hlo : (110130 : ℝ) ≤ ((1000328278743 / 1000000000000) * (1327 / 2) / 2) ^ 2 := by
    norm_num only
  have hψ := psi_k137_second (hlo.trans hsq.1) (hsq.2.trans (by norm_num only))
  have hy : (663 / 2 : ℝ) ≤ y := by
    dsimp only [y]; linarith only [hL.1]
  have h :=
    quarter_bridge_boundary_lower (by norm_num only : (0 : ℝ) < 663 / 2) hy
      (by norm_num only : (0 : ℝ) ≤ 62) hψ
  linarith only [h]

/-- Transfer the signed third-cell Chebyshev estimate to its Abel boundary. -/
theorem gaussian_third_boundary_le {L : ℝ} (hL : L ∈ Set.Icc 664 (2657 / 4)) :
    let y := (125044806547 / 125000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.074 := by
  intro y
  have hsq :=
    k137_scaled_square_mem (s := 125044806547 / 125000000000) (by norm_num only) (by norm_num only)
      hL
  have hψ :=
    psi_k137_third
      ((by norm_num only : (110303 : ℝ) ≤ ((125044806547 / 125000000000) * 664 / 2) ^ 2).trans
        hsq.1)
      (hsq.2.trans (by norm_num only))
  have hy : (663 / 2 : ℝ) ≤ y := by
    dsimp only [y]; linarith only [hL.1]
  have h :=
    quarter_bridge_boundary_lower (by norm_num only : (0 : ℝ) < 663 / 2) hy
      (by norm_num only : (0 : ℝ) ≤ 65) hψ
  linarith only [h]

/-- Under RH, the signed boundary and principal Abel integral for the
second K137 cell together cost at most 0.123. -/
theorem gaussian_second_abel_le (hRH : RiemannHypothesis) {L : ℝ}
    (hL : L ∈ Set.Icc (1327 / 2) 664) :
    let y := (1000328278743 / 1000000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) -
        4 *
          (∫ t in y ^ 2..y ^ 2 * Real.exp (21 / 8),
            (Chebyshev.psi t - t) * deriv (quarterWeight656 (y ^ 2)) t) ≤
      0.123 := by
  intro y
  have hy : y ∈ Set.Icc (663 / 2) (1329 / 4) :=
    ⟨by
      dsimp only [y]; linarith only [hL.1], by
      dsimp only [y]; linarith only [hL.2]⟩
  have hb := gaussian_second_boundary_le hL
  change -4 * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.070 at hb
  linarith only [hb, gaussian_first_integral_le hRH hy]

/-- Under RH, the signed boundary and principal Abel integral for the
third K137 cell together cost at most 0.127. -/
theorem gaussian_third_abel_le (hRH : RiemannHypothesis) {L : ℝ} (hL : L ∈ Set.Icc 664 (2657 / 4)) :
    let y := (125044806547 / 125000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) -
        4 *
          (∫ t in y ^ 2..y ^ 2 * Real.exp (21 / 8),
            (Chebyshev.psi t - t) * deriv (quarterWeight656 (y ^ 2)) t) ≤
      0.127 := by
  intro y
  have hy : y ∈ Set.Icc (663 / 2) (1329 / 4) :=
    ⟨by
      dsimp only [y]; linarith only [hL.1], by
      dsimp only [y]; linarith only [hL.2]⟩
  have hb := gaussian_third_boundary_le hL
  change -4 * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.074 at hb
  linarith only [hb, gaussian_first_integral_le hRH hy]

/-- Transfer the first K197 cell's signed psi bound to the Abel boundary. -/
theorem gaussian_k197_first_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (2657 / 4) (2659 / 4)) :
    let y := (500186760939 / 500000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.110 := by
  intro y
  have hsq :=
    k137_scaled_square_mem (s := 500186760939 / 500000000000) (by norm_num only) (by norm_num only)
      hL
  have hlo : (110389 : ℝ) ≤ ((500186760939 / 500000000000) * (2657 / 4) / 2) ^ 2 := by norm_num only
  have hψ := psi_k197_first (hlo.trans hsq.1) (hsq.2.trans (by norm_num only))
  have hy : (663 / 2 : ℝ) ≤ y := by
    dsimp only [y]
    linarith only [hL.1]
  have h :=
    quarter_bridge_boundary_lower (by norm_num only : (0 : ℝ) < 663 / 2) hy
      (by norm_num only : (0 : ℝ) ≤ 97) hψ
  linarith only [h]

/-- Abel boundary cost on compressed K197 cell 2. -/
theorem gaussian_k197_cell2_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (2659 / 4) (2661 / 4)) :
    let y := (12505045329 / 12500000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.089 := by
  intro y
  have hsq :=
    k137_scaled_square_mem (s := 12505045329 / 12500000000) (by norm_num only) (by norm_num only) hL
  have hlo : (110562 : ℝ) ≤ ((12505045329 / 12500000000) * (2659 / 4) / 2) ^ 2 := by norm_num only
  have hψ := psi_k197_cell2 (hlo.trans hsq.1) (hsq.2.trans (by norm_num only))
  have hy : (663 / 2 : ℝ) ≤ y := by
    dsimp only [y]
    linarith only [hL.1]
  have h :=
    quarter_bridge_boundary_lower (by norm_num only : (0 : ℝ) < 663 / 2) hy
      (by norm_num only : (0 : ℝ) ≤ 78) hψ
  linarith only [h]

/-- Abel boundary cost on compressed K197 cell 3. -/
theorem gaussian_k197_cell3_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (2661 / 4) (2665 / 4)) :
    let y := (1000433684769 / 1000000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.077 := by
  intro y
  have hsq :=
    k137_scaled_square_mem (s := 1000433684769 / 1000000000000) (by norm_num only)
      (by norm_num only) hL
  have hlo : (110735 : ℝ) ≤ ((1000433684769 / 1000000000000) * (2661 / 4) / 2) ^ 2 := by
    norm_num only
  have hψ := psi_k197_cell3 (hlo.trans hsq.1) (hsq.2.trans (by norm_num only))
  have hy : (663 / 2 : ℝ) ≤ y := by
    dsimp only [y]
    linarith only [hL.1]
  have h :=
    quarter_bridge_boundary_lower (by norm_num only : (0 : ℝ) < 663 / 2) hy
      (by norm_num only : (0 : ℝ) ≤ 68) hψ
  linarith only [h]

/-- Abel boundary cost on compressed K197 cell 4. -/
theorem gaussian_k197_cell4_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (2665 / 4) (2669 / 4)) :
    let y := (500246832053 / 500000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.086 := by
  intro y
  have hsq :=
    k137_scaled_square_mem (s := 500246832053 / 500000000000) (by norm_num only) (by norm_num only)
      hL
  have hlo : (111081 : ℝ) ≤ ((500246832053 / 500000000000) * (2665 / 4) / 2) ^ 2 := by norm_num only
  have hψ := psi_k197_cell4 (hlo.trans hsq.1) (hsq.2.trans (by norm_num only))
  have hy : (663 / 2 : ℝ) ≤ y := by
    dsimp only [y]
    linarith only [hL.1]
  have h :=
    quarter_bridge_boundary_lower (by norm_num only : (0 : ℝ) < 663 / 2) hy
      (by norm_num only : (0 : ℝ) ≤ 76) hψ
  linarith only [h]

/-- Abel boundary cost on compressed K197 cell 5. -/
theorem gaussian_k197_cell5_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (2669 / 4) (2671 / 4)) :
    let y := (1000553460733 / 1000000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.095 := by
  intro y
  have hsq :=
    k137_scaled_square_mem (s := 1000553460733 / 1000000000000) (by norm_num only)
      (by norm_num only) hL
  have hlo : (111428 : ℝ) ≤ ((1000553460733 / 1000000000000) * (2669 / 4) / 2) ^ 2 := by
    norm_num only
  have hψ := psi_k197_cell5 (hlo.trans hsq.1) (hsq.2.trans (by norm_num only))
  have hy : (663 / 2 : ℝ) ≤ y := by
    dsimp only [y]
    linarith only [hL.1]
  have h :=
    quarter_bridge_boundary_lower (by norm_num only : (0 : ℝ) < 663 / 2) hy
      (by norm_num only : (0 : ℝ) ≤ 84) hψ
  linarith only [h]

private theorem k197_boundary_from_row {s a b A B e C L : ℝ} (hs : 1 ≤ s) (ha : (663 : ℝ) ≤ a)
    (hL : L ∈ Set.Icc a b) (hlo : A ≤ (s * a / 2) ^ 2) (hhi : (s * b / 2) ^ 2 ≤ B) (he : 0 ≤ e)
    (hψ : ∀ x : ℝ, A ≤ x → x ≤ B → -e ≤ Chebyshev.psi x - x)
    (hC : 4 * (9319732 / 100000000 : ℝ) * e / (663 / 2) ≤ C) :
    let y := s * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ C := by
  intro y
  have hL0 : 0 ≤ L := ((by norm_num only : (0 : ℝ) ≤ 663).trans ha).trans hL.1
  have hsq :=
    k137_scaled_square_mem (zero_le_one.trans hs) ((by norm_num only : (0 : ℝ) ≤ 663).trans ha) hL
  have hy : (663 / 2 : ℝ) ≤ y := by
    dsimp only [y]
    linarith only [ha, hL.1, mul_le_mul_of_nonneg_right hs hL0]
  have h :=
    quarter_bridge_boundary_lower (by norm_num only : (0 : ℝ) < 663 / 2) hy he
      (hψ ((s * L / 2) ^ 2) (hlo.trans hsq.1) (hsq.2.trans hhi))
  linarith only [h, hC]

/-- Abel boundary cost on compressed K197 cell 6. -/
theorem gaussian_k197_cell6_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (2671 / 4) (2675 / 4)) :
    let y := (1000583290791 / 1000000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.096 := by
  apply
    k197_boundary_from_row (s := 1000583290791 / 1000000000000) (A := 111602) (B := 111938) (e :=
      85) (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell6 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 7. -/
theorem gaussian_k197_cell7_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (2675 / 4) (2679 / 4)) :
    let y := (1000642814919 / 1000000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.087 := by
  apply
    k197_boundary_from_row (s := 1000642814919 / 1000000000000) (A := 111950) (B := 112286) (e :=
      77) (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell7 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 8. -/
theorem gaussian_k197_cell8_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (2679 / 4) (2683 / 4)) :
    let y := (1000702158417 / 1000000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.085 := by
  apply
    k197_boundary_from_row (s := 1000702158417 / 1000000000000) (A := 112298) (B := 112635) (e :=
      75) (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell8 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 9. -/
theorem gaussian_k197_cell9_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (2683 / 4) (2685 / 4)) :
    let y := (1000761322111 / 1000000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.111 := by
  apply
    k197_boundary_from_row (s := 1000761322111 / 1000000000000) (A := 112647) (B := 112816) (e :=
      98) (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell9 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 10. -/
theorem gaussian_k197_cell10_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (2685 / 4) (2686 / 4)) :
    let y := (1000790836787 / 1000000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.142 := by
  apply
    k197_boundary_from_row (s := 1000790836787 / 1000000000000) (A := 112822) (B := 112907) (e :=
      126) (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell10 hl hu) (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
