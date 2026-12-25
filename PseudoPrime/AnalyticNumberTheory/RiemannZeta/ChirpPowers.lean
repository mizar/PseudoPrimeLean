/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpColumns
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.MeshChirp
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpError
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpWalk
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpInteger

/-! # Reusing the rounded residual powers across block rotations -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Taylor coefficients starting at the fixed-point unit. These depend only
on the column residual and can be reused at every block of a band. -/
def chirpPower (r : ℤ × ℤ) (j : ℕ) : ℤ × ℤ :=
  chirpCoeff (2 ^ 80, 0) r j

/-- For a unit start the initial error vanishes. Iterating the walk bound
through degree ten costs at most 18 times 1023 rounding units. -/
private theorem unit_walk_error {p x : ℕ → ℂ} {n : ℕ} (hn : n ≤ 10) (w : ChirpWalk p x n 16 2)
    (h : p 0 = x 0) : ‖p n - x n‖ ≤ 18414 / 2 ^ 80 := by
  have hb (j : ℕ) (hj : j ≤ n) : 18 * (2 : ℝ) ^ j - 18 ≤ 18414 := by
    have ht := pow_le_pow_right₀ (by norm_num only : (1 : ℝ) ≤ 2) (hj.trans hn)
    linarith only [ht]
  refine (walk_bound w (fun j ↦ 18 * 2 ^ j - 18) ?_ ?_ ?_ n le_rfl).trans ?_
  · rw [h, sub_self, norm_zero, pow_zero]
    norm_num only
  · intro j hj
    linarith only [hb j hj.le]
  · intro j _
    rw [pow_succ]
    linarith only
  · linarith only [hb n le_rfl]

/-- The reusable coefficient approximates the exact normalized power through
degree ten when the residual has at most one binary unit of error. -/
theorem chirp_power_error {r : ℤ × ℤ} {z : ℂ} (hz : ‖z‖ ≤ 1.571)
    (hr : ‖chirpDecode r - z‖ ≤ 1 / 2 ^ 80) {j : ℕ} (hj : j < 11) :
    ‖chirpDecode (chirpPower r j) - z ^ j / (j.factorial : ℂ)‖ ≤ 18414 / 2 ^ 80 := by
  have w :=
    chirp_coeff_walk (2 ^ 80, 0) 0 (w := 1)
      (by
        rw [norm_one]; norm_num only)
      hz hr j
  have hu : meshChirp 0 = 1 := by
    simp only [meshChirp, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, zero_mul,
      Complex.exp_zero]
  simp only [Fin.val_zero, Nat.cast_zero, hu, one_mul, mul_one] at w
  apply unit_walk_error (Nat.le_of_lt_succ hj) w
  simp only [chirpCoeff, chirpDecode, chirpValue, Int.cast_pow, Int.cast_ofNat, Int.cast_zero,
    zero_mul, add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    div_self (pow_ne_zero 80 (by norm_num only : (2 : ℂ) ≠ 0))]

/-- One rounded product of an amplitude and a previously rounded power
costs at most 175029 units, including both input errors. -/
private theorem power_product_error {p q a b y : ℂ} (ha : ‖a‖ ≤ 8) (hb : ‖b‖ ≤ 2)
    (hp : ‖p - a‖ ≤ 4651 / 2 ^ 80) (hq : ‖q - b‖ ≤ 18414 / 2 ^ 80) (hy : ‖y - p * q‖ ≤ 1 / 2 ^ 80) :
    ‖y - a * b‖ ≤ 175029 / 2 ^ 80 := by
  have hh : ‖p‖ ≤ 9 := by linarith only [norm_le_norm_sub_add p a, hp, ha]
  have hx := mul_le_mul hh hq (norm_nonneg _) (by norm_num only : (0 : ℝ) ≤ 9)
  have hz := mul_le_mul hp hb (norm_nonneg _) ((norm_nonneg _).trans hp)
  have h : ‖p * q - a * b‖ ≤ 9 * (18414 / 2 ^ 80) + 4651 / 2 ^ 80 * 2 := by
    rw [show p * q - a * b = p * (q - b) + (p - a) * b by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add hx hz
  linarith only [norm_sub_le_norm_sub_add_norm_sub y (p * q) (a * b), hy, h]

/-- Reusing the powers yields an error within the five-million-unit
allowance of the existing bin theorem, uniformly for all eleven degrees. -/
theorem chirp_product_error {w z : ℂ} {p r : ℤ × ℤ} {k : Fin 4096} (hw : ‖w‖ ≤ 8) (hz : ‖z‖ ≤ 1.571)
    (hp : ‖chirpDecode p - w * meshChirp k.val‖ ≤ 4651 / 2 ^ 80)
    (hr : ‖chirpDecode r - z‖ ≤ 1 / 2 ^ 80) {j : ℕ} (hj : j < 11) :
    ‖chirpDecode (chirpMulDiv p (chirpPower r j) 1) -
          w * (z ^ j / (j.factorial : ℂ)) * meshChirp k.val‖ ≤
      175029 / 2 ^ 80 := by
  have hm := chirp_mul_div_error p (chirpPower r j) (Nat.zero_lt_succ 0)
  rw [Nat.cast_one, div_one] at hm
  rw [mul_right_comm w]
  refine power_product_error ?_ (residual_norm z hz j) hp (chirp_power_error hz hr hj) hm
  rw [norm_mul, norm_meshChirp, mul_one]
  exact hw

/-- Apply the reusable residual power to a column's current amplitude.
The two components are rounded only after this multiplication. -/
def ChirpColumn.powerCoeff (p : ChirpColumn) (j : ℕ) : ℤ × ℤ :=
  chirpMulDiv p.start (chirpPower (0, p.delta) j) 1

/-- Frequency sum of one component, selected by the projection s.
This is the mathematical specification of the input packing pass. -/
def chirpPowerChannel {m : ℕ} (p : Fin m → ChirpColumn) (s : ℤ × ℤ → ℤ) (j : ℕ) : Fin 4096 → ℤ :=
  chirpIntBins (fun i ↦ (p i).freq) (fun i ↦ s ((p i).powerCoeff j))

/-- The two common kernel words and all eleven pairs of coefficient words
are completely specified by the per-column data and the inverse chirp. -/
def chirpFromPowers {m : ℕ} (p : Fin m → ChirpColumn) (c d : Fin 4096 → ℤ) : ChirpSource :=
  chirpSource (chirpPowerChannel p Prod.fst) (chirpPowerChannel p Prod.snd) c d

/-- The analytic input obligations reduce to the starting amplitudes,
residuals and one common inverse chirp. All eleven Taylor layer bounds
and all digit capacities follow using the reusable powers. -/
theorem chirp_inputs_of_powers {m : ℕ} (p : Fin m → ChirpColumn) {w z : Fin m → ℂ}
    {c d : Fin 4096 → ℤ} (hm : m ≤ 5500) (hw : ∑ i, ‖w i‖ ≤ 7.428) (hz : ∀ i, ‖z i‖ ≤ 1.571)
    (ht : ∀ i, ‖chirpValue (c i) (d i) - (meshChirp i.val)⁻¹‖ ≤ 1 / 2 ^ 80)
    (hp : ∀ i, ‖chirpDecode (p i).start - w i * meshChirp (p i).freq.val‖ ≤ 4651 / 2 ^ 80)
    (hr : ∀ i, ‖chirpDecode (0, (p i).delta) - z i‖ ≤ 1 / 2 ^ 80) :
    ChirpInputs (fun i ↦ (p i).freq) w z (chirpPowerChannel p Prod.fst)
      (chirpPowerChannel p Prod.snd) c d := by
  unfold chirpPowerChannel
  refine chirp_inputs_of_columns hm hw hz ht ?_
  intro j hj i
  have hi := (Finset.single_le_sum (fun l _ ↦ norm_nonneg (w l)) (Finset.mem_univ i)).trans hw
  have hw' : ‖w i‖ ≤ 8 := by linarith only [hi]
  exact (chirp_product_error hw' (hz i) (hp i) (hr i) hj).trans (by norm_num only)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
