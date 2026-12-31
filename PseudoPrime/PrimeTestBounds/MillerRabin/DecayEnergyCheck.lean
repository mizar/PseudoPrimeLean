/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineDecayEnergy
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineDecayEnergy
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayRound
import Mathlib.Tactic.Ring
public meta import Lean

/-! # Short exact checks for the decay energy -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Advance one nonnegative height on the decay grid. The right endpoint
and all following positions have height zero. -/
private def decayNextNat (i a : ℕ) : ℕ :=
  if 289279 ≤ i then 0 else (20480 + 40959 * a) / 40961

/-- On the decay interval the odd divisor admits exact rounding by one
division. At the last grid point the endpoint rule overrides rounding. -/
private theorem decay_next_nat_eq {i : ℕ} (hi : 66561 ≤ i) (a : ℕ) :
    refinedEnergyNext i (a : ℤ) = (decayNextNat i a : ℤ) := by
  unfold refinedEnergyNext decayNextNat
  by_cases h : 289279 ≤ i
  · rw [ite_eq_left (Or.inr h), ite_eq_left h, refinedSplineSample,
      ite_eq_left (Or.inr (Nat.succ_le_succ h)), Nat.cast_zero]
  · have hn := not_or.mpr ⟨Nat.not_lt.mpr hi, h⟩
    rw [ite_eq_right hn, ite_eq_right h, refinedDecaySample]
    exact decay_round_nat_eq a

/-- For a starting index and nonnegative height, accumulate the energy and
the following height using only natural numbers. -/
private def decayEnergyNat (i a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, a)
  | n + 1 =>
    let b := decayNextNat i a
    let tail := decayEnergyNat (i + 1) b n
    (a * (2 * a + b) + tail.1, tail.2)

/-- At each step the factored energy agrees with the signed quadratic
expression. Induction identifies both the energy and the terminal height. -/
private theorem decay_energy_nat_eq (i a n : ℕ) (hi : 66561 ≤ i) :
    refinedEnergyBlock i (a : ℤ) n =
      (((decayEnergyNat i a n).1 : ℤ), ((decayEnergyNat i a n).2 : ℤ)) := by
  induction n generalizing i a with
  | zero => rfl
  | succ n ih =>
    rw [refinedEnergyBlock, decayEnergyNat, decay_next_nat_eq hi]
    dsimp only
    rw [ih _ _ (Nat.le_succ_of_le hi)]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact congrArg (fun x ↦ (x, ((decayEnergyNat (i + 1) (decayNextNat i a) n).2 : ℤ))) (by ring)

/-- Join adjacent natural energy intervals at their common height.
Only small closed equalities are needed at the leaves. -/
private theorem decay_energy_nat_join (i a m n b c x y : ℕ) (hl : decayEnergyNat i a m = (x, b))
    (hr : decayEnergyNat (i + m) b n = (y, c)) : decayEnergyNat i a (m + n) = (x + y, c) := by
  induction m generalizing i a x with
  | zero =>
    rw [decayEnergyNat, Prod.mk.injEq] at hl
    rw [Nat.add_zero] at hr
    rw [Nat.zero_add, ← hl.1, Nat.zero_add, hl.2, hr]
  | succ m ih =>
    rw [decayEnergyNat, Prod.mk.injEq] at hl
    rw [Nat.succ_add]
    simp only [decayEnergyNat]
    rw [← hl.1, Nat.add_assoc,
      ih _ _ _ (Prod.ext rfl hl.2)
        (by
          rw [Nat.add_right_comm i 1 m]
          exact hr)]

/-- A checked chain of nonnegative blocks certifies the original signed
energy and the following height from the bridge onwards. -/
private theorem decay_energy_checked (d a n x b : ℕ) (h : decayEnergyNat (66561 + d) a n = (x, b)) :
    refinedDecayEnergyBlock (66561 + d) (a : ℤ) n = ((x : ℤ), (b : ℤ)) := by
  rw [refinedDecayEnergyBlock, decay_energy_nat_eq _ _ _ (Nat.le_add_right _ _), h]

/-- Propose the energy and terminal height of at most sixteen steps.
The reflexivity proof is checked against both values by the kernel. -/
private meta def energyLeaf (i a n : ℕ) : ℕ × ℕ × Lean.Expr :=
  Id.run do
    let mut b := a
    let mut x := 0
    for j in [:n] do
      let c := if 289279 ≤ i + j then 0 else (20480 + 40959 * b) / 40961
      x := x + b * (2 * b + c)
      b := c
    let nat := Lean.mkConst ``Nat
    let pair :=
      Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) nat nat (Lean.mkNatLit x)
        (Lean.mkNatLit b)
    let ty := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) nat nat
    return (x, b, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) ty pair)

/-- Compose independent short checks. Each link explicitly records the
intermediate height and the two energies, so evaluating a later link
does not recompute the earlier samples. -/
private meta def energyProof (i a n : ℕ) : Lean.Expr :=
  Id.run do
    let mut part := energyLeaf i a (min 16 n)
    for k in [1:(n + 15) / 16] do
      let m := 16 * k
      let r := min 16 (n - m)
      let (x, b, hl) := part
      let (y, c, hr) := energyLeaf (i + m) b r
      let args := #[i, a, m, r, b, c, x, y].map Lean.mkNatLit
      let h := Lean.mkAppN (Lean.mkConst ``decay_energy_nat_join) (args ++ #[hl, hr])
      part := (x + y, c, h)
    let (x, b, h) := part
    let args := #[i - 66561, a, n, x, b].map Lean.mkNatLit
    return Lean.mkAppN (Lean.mkConst ``decay_energy_checked) (args.push h)

elab "decayEnergy% " i:num a:num n:num : term => return energyProof i.getNat a.getNat n.getNat

end PseudoPrime.PrimeTestBounds.MillerRabin
