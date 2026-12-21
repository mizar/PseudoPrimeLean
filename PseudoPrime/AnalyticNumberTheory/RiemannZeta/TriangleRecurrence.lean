/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrianglePower
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleEndpoints

/-! # Stability of the sine recurrence on a long uniform grid -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Factor the real second-order difference as two first-order
complex differences with unit multipliers. -/
private theorem sine_factor {c : ℝ} (hc : |c| ≤ 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z + (starRingEnd ℂ) z = ↑(2 * c) ∧ z * (starRingEnd ℂ) z = 1 := by
  let z := Complex.exp (↑(Real.arccos c) * Complex.I)
  have hn : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨z, hn, ?_, ?_⟩
  · rw [Complex.add_conj, show z.re = _ from Complex.exp_ofReal_mul_I_re (Real.arccos c),
      Real.cos_arccos (abs_le.mp hc).1 (abs_le.mp hc).2]
  · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one]

/-- If the first N local residuals are bounded by ε, the first difference
in the rotating coordinate grows at most linearly. -/
private theorem sine_first_error {N : ℕ} {e : ℕ → ℝ} {c ε : ℝ} {z : ℂ} (hn : ‖z‖ = 1)
    (ha : z + (starRingEnd ℂ) z = ↑(2 * c)) (hm : z * (starRingEnd ℂ) z = 1) (h0 : e 0 = 0)
    (h1 : |e 1| ≤ ε) (hr : ∀ j : ℕ, j < N → |e (j + 2) - 2 * c * e (j + 1) + e j| ≤ ε) (k : ℕ)
    (hk : k ≤ N) : ‖(e (k + 1) : ℂ) - (starRingEnd ℂ) z * e k‖ ≤ ((k : ℝ) + 1) * ε := by
  induction k with
  | zero =>
    simpa only [h0, Nat.cast_zero, Complex.ofReal_zero, mul_zero, sub_zero, Complex.norm_real,
      Real.norm_eq_abs, zero_add, one_mul] using h1
  | succ k ih =>
    let d := (e (k + 1) : ℂ) - (starRingEnd ℂ) z * e k
    let r := e (k + 2) - 2 * c * e (k + 1) + e k
    have he : (e (k + 2) : ℂ) - (starRingEnd ℂ) z * e (k + 1) = z * d + (r : ℂ) := by
      dsimp only [r, d]
      rw [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, ← ha, mul_sub, ←
        mul_assoc z ((starRingEnd ℂ) z), hm]
      ring
    rw [he, Nat.cast_succ]
    apply (norm_add_le _ _).trans
    rw [norm_mul, hn, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (add_le_add (ih (Nat.le_of_succ_le hk)) (hr k hk)).trans_eq (by ring)

/-- Quadratic forward error for the sine recurrence. This holds even
when the two roots coincide, without dividing by a small sine. -/
private theorem sine_recurrence_prefix {N : ℕ} {e : ℕ → ℝ} {c ε : ℝ} (hc : |c| ≤ 1) (h0 : e 0 = 0)
    (h1 : |e 1| ≤ ε) (hr : ∀ j : ℕ, j < N → |e (j + 2) - 2 * c * e (j + 1) + e j| ≤ ε) (k : ℕ)
    (hk : k ≤ N) : |e k| ≤ (k : ℝ) * ((k : ℝ) + 1) / 2 * ε := by
  obtain ⟨z, hn, ha, hm⟩ := sine_factor hc
  induction k with
  | zero => rw [h0, abs_zero, Nat.cast_zero, zero_mul, zero_div, zero_mul]
  | succ k ih =>
    have h := norm_le_norm_sub_add (e (k + 1) : ℂ) ((starRingEnd ℂ) z * e k)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_conj, hn, one_mul,
      Complex.norm_real, Real.norm_eq_abs] at h
    rw [Nat.cast_succ]
    exact
      (h.trans
            (add_le_add (sine_first_error hn ha hm h0 h1 hr k (Nat.le_of_succ_le hk))
              (ih (Nat.le_of_succ_le hk)))).trans_eq
        (by ring)

/-- Quadratic forward error for the sine recurrence. This holds even
when the two roots coincide, without dividing by a small sine. -/
theorem sine_recurrence_error {e : ℕ → ℝ} {c ε : ℝ} (hc : |c| ≤ 1) (h0 : e 0 = 0) (h1 : |e 1| ≤ ε)
    (hr : ∀ j : ℕ, |e (j + 2) - 2 * c * e (j + 1) + e j| ≤ ε) (k : ℕ) :
    |e k| ≤ (k : ℝ) * ((k : ℝ) + 1) / 2 * ε := by
  exact sine_recurrence_prefix hc h0 h1 (fun j _ ↦ hr j) k le_rfl

/-- The exact sine column for one proposed center. -/
@[expose]
noncomputable def sineColumn (r : ℝ) (j : ℕ) : ℝ :=
  2 * Real.sin (r * (j / 512 : ℝ)) / r

/-- Addition and subtraction of the step give the exact recurrence. -/
private theorem sine_column_step (r : ℝ) (j : ℕ) :
    sineColumn r (j + 2) - 2 * Real.cos (r / 512) * sineColumn r (j + 1) + sineColumn r j = 0 := by
  let t := r * (((j + 1 : ℕ) : ℝ) / 512)
  have ha : r * (((j + 2 : ℕ) : ℝ) / 512) = t + r / 512 := by
    dsimp only [t]
    rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    ring
  have hb : r * (j / 512 : ℝ) = t - r / 512 := by
    dsimp only [t]
    rw [Nat.cast_add, Nat.cast_one]
    ring
  unfold sineColumn
  rw [ha, hb, Real.sin_add, Real.sin_sub]
  dsimp only [t]
  ring

/-- With 23 decimal places of local accuracy each ordinate contributes
at most 10⁻¹¹ absolute error at any required grid index. -/
theorem sine_column_error {r c : ℝ} {u : ℕ → ℝ} (hr : 14 ≤ r) (hc : |c| ≤ 1)
    (hd : |c - Real.cos (r / 512)| ≤ 1 / 10 ^ 23) (h0 : u 0 = 0)
    (h1 : |u 1 - sineColumn r 1| ≤ 3 / 10 ^ 23)
    (hu : ∀ j : ℕ, j < 389632 → |u (j + 2) - 2 * c * u (j + 1) + u j| ≤ 1 / 10 ^ 23) {k : ℕ}
    (hk : k ≤ 389632) : |u k - sineColumn r k| ≤ 1 / 10 ^ 11 := by
  let e := fun j ↦ u j - sineColumn r j
  have he : e 0 = 0 := by
    simp only [e, sineColumn, h0, Nat.cast_zero, zero_div, mul_zero, Real.sin_zero, sub_zero]
  have hs (j : ℕ) : |sineColumn r j| ≤ 1 := by
    have hp : 0 < r := by linarith only [hr]
    rw [sineColumn, abs_div, abs_of_pos hp, abs_mul, abs_of_pos two_pos, div_le_iff₀ hp]
    linarith only [hr, Real.abs_sin_le_one (r * (j / 512 : ℝ))]
  have hstep (j : ℕ) (hj : j < 389632) : |e (j + 2) - 2 * c * e (j + 1) + e j| ≤ 3 / 10 ^ 23 := by
    have h := mul_le_mul hd (hs (j + 1)) (abs_nonneg _) (by norm_num only)
    rw [← abs_mul] at h
    dsimp only [e]
    have heq := sine_column_step r j
    apply abs_le.mpr
    constructor <;>
      linarith only [heq, (abs_le.mp h).1, (abs_le.mp h).2, (abs_le.mp (hu j hj)).1,
        (abs_le.mp (hu j hj)).2]
  have he1 : |e 1| ≤ 3 / 10 ^ 23 := h1
  have h := sine_recurrence_prefix hc he he1 hstep k hk
  have hk' : (k : ℝ) ≤ 389632 := by exact_mod_cast hk
  have hb :=
    mul_le_mul hk' (add_le_add_left hk' (1 : ℝ)) (add_nonneg (Nat.cast_nonneg _) one_pos.le)
      (by norm_num only)
  exact h.trans (by linarith only [hb])

/-- Integer sine recurrence. The state at j stores the values at j and
j+1 in units of 10⁻²⁴. The input c is the cosine on the same scale. -/
@[expose]
def sineState (c a : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, a)
  | j + 1 =>
    let v := sineState c a j
    (v.2, 2 * c * v.2 / 10 ^ 24 - v.1)

/-- A single rounded recurrence step loses less than one grid unit.
Euclidean division gives the same estimate for negative terms. -/
private theorem sine_round_step (c x y : ℤ) :
    |((↑(2 * c * y / 10 ^ 24 - x : ℤ) : ℝ) / 10 ^ 24) -
            2 * ((c : ℝ) / 10 ^ 24) * ((y : ℝ) / 10 ^ 24) +
          (x : ℝ) / 10 ^ 24| ≤
      1 / 10 ^ 23 := by
  let z := 2 * c * y
  have hl := (Int.cast_le (R := ℝ)).mpr (Int.ediv_mul_le z (by decide : (10 : ℤ) ^ 24 ≠ 0))
  have hu :=
    (Int.cast_lt (R := ℝ)).mpr (Int.lt_ediv_add_one_mul_self z (by decide : (0 : ℤ) < 10 ^ 24))
  simp only [z, Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_pow, Int.cast_ofNat] at hl hu
  rw [Int.cast_sub]
  apply abs_le.mpr
  constructor <;> linarith only [hl, hu]

/-- The numeric column follows the exact sine to within 10⁻¹¹ at
every grid point, given a certified integer start and cosine. -/
theorem sine_state_error {r : ℝ} {c a : ℤ} (hr : 14 ≤ r) (hc : |(c : ℝ) / 10 ^ 24| ≤ 1)
    (hd : |(c : ℝ) / 10 ^ 24 - Real.cos (r / 512)| ≤ 1 / 10 ^ 23)
    (ha : |(a : ℝ) / 10 ^ 24 - sineColumn r 1| ≤ 1 / 10 ^ 23) {k : ℕ} (hk : k ≤ 389632) :
    |((sineState c a k).1 : ℝ) / 10 ^ 24 - sineColumn r k| ≤ 1 / 10 ^ 11 := by
  refine
    sine_column_error (u := fun j ↦ ((sineState c a j).1 : ℝ) / 10 ^ 24) hr hc hd ?_
      (ha.trans (by norm_num only)) ?_ hk
  · rw [sineState, Int.cast_zero, zero_div]
  · intro j _
    exact sine_round_step c (sineState c a j).1 (sineState c a j).2

/-- A start pair encloses the cosine and first sine value on the
decimal grid; the bound on the cosine ensures stable propagation. -/
@[expose]
def SineStart (r : ℝ) (p : ℤ × ℤ) : Prop :=
  |(p.1 : ℝ) / 10 ^ 24| ≤ 1 ∧
    |(p.1 : ℝ) / 10 ^ 24 - Real.cos (r / 512)| ≤ 1 / 10 ^ 23 ∧
    |(p.2 : ℝ) / 10 ^ 24 - sineColumn r 1| ≤ 1 / 10 ^ 23

/-- The integer sine test sums the first state coordinates before
taking absolute values, retaining all cancellation between columns. -/
@[expose]
def SineStateGrid (p : Fin 300 → ℤ × ℤ) : Prop :=
  ∀ j : ℕ, 6656 ≤ j → j ≤ 389632 → |∑ i, (sineState (p i).1 (p i).2 j).1| ≤ 885 * 10 ^ 21

/-- Convert the integer recurrence bound into the exact sine test.
All 300 column errors together cost at most three billionths. -/
theorem sine_grid_of_states {p : Fin 300 → ℤ × ℤ} (hp : ∀ i, SineStart (triangleCenter i) (p i))
    (hg : SineStateGrid p) : TriangleSineGrid := by
  intro j hj hk
  let u := fun i ↦ (sineState (p i).1 (p i).2 j).1
  let f := fun i ↦ sineColumn (triangleCenter i) j
  have he (i : Fin 300) : |(u i : ℝ) / 10 ^ 24 - f i| ≤ 1 / 10 ^ 11 := by
    have hr : (14 : ℝ) < triangleCenter i := by exact_mod_cast (centers_range i).1
    exact sine_state_error hr.le (hp i).1 (hp i).2.1 (hp i).2.2 hk
  have h :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ he i))
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Int.cast_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  have hu : |((∑ i, u i : ℤ) : ℝ)| ≤ 885 * 10 ^ 21 := by
    rw [← Int.cast_abs]
    exact_mod_cast hg j hj hk
  change |∑ i, f i| ≤ _
  apply abs_le.mpr
  constructor <;>
    linarith only [(abs_le.mp hu).1, (abs_le.mp hu).2, (abs_le.mp h).1, (abs_le.mp h).2]

/-- Under RH, the rational endpoint checks, certified starts and
integer recurrence bound imply the full triangular estimate. -/
theorem psi_6649_of_states (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x)
    (hz : ∀ i, triangleCheck (triangleCenter i) = true) {p : Fin 300 → ℤ × ℤ}
    (hp : ∀ i, SineStart (triangleCenter i) (p i)) (hg : SineStateGrid p) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.649 (Real.log x)) := by
  exact psi_6649_of_checks hRH hx hz (sine_grid_of_states hp hg)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
