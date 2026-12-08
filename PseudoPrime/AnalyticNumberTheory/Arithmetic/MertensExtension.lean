/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.MobiusSegment
import all PseudoPrime.AnalyticNumberTheory.Arithmetic.MobiusSegment
import all PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevMobius

/-! # Extend a certified Mertens table without rechecking its initial entries -/

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- A verified initial range and factor steps on the new range suffice to
extend a Möbius table. A factor step reads a strictly smaller argument,
which may lie anywhere in the already verified range. -/
private theorem moebius_of_tail_factors {start bound : ℕ} (mu : ℕ → ℤ)
    (hbase : ∀ n, 0 < n → n ≤ start → mu n = ArithmeticFunction.moebius n)
    (hstep :
      ∀ n, start < n → n ≤ bound → ∃ p m, p.Prime ∧ n = p * m ∧ mu n = if p ∣ m then 0 else -mu m) :
    ∀ n, 0 < n → n ≤ bound → mu n = ArithmeticFunction.moebius n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hb
    by_cases h : n ≤ start
    · exact hbase n hn h
    obtain ⟨p, m, hp, he, hv⟩ := hstep n (lt_of_not_ge h) hb
    have hpos : 0 < m :=
      Nat.pos_of_ne_zero (fun hm ↦ (Nat.ne_of_gt hn) (by rw [he, hm, Nat.mul_zero]))
    have hlt : m < n := by
      simpa only [Nat.one_mul, ← he] using Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
    rw [hv, ih m hlt hpos (hlt.le.trans hb), he, moebius_mul_prime_step hp]

/-- Independent blocks of candidate prime factors extend a correct Mertens
table without testing its initial entries again. The initial table must
include one, and all new entries must lie below the squared sieve limit. -/
public theorem mobius_prefix_extend_of_factors {limit fact count : ℕ} (edge : ℕ → ℕ)
    (hfact : fact = limit.factorial) (hfirst : 1 ≤ edge 0) (hbound : edge count < (limit + 1) ^ 2)
    (factor : ℕ → ℕ) (values : ℕ → ℤ) (hbase : ∀ n ≤ edge 0, values n = mobiusPrefix n)
    (hcheck :
      ∀ j < count,
        mobiusFactorBlockCheck limit fact (edge j) (edge (j + 1)) factor (mobiusFromPrefix values) =
          true) :
    ∀ m ≤ edge count, values m = mobiusPrefix m := by
  have hμone : mobiusFromPrefix values 1 = 1 :=
    (mobius_from_prefix_eq values hbase (by decide) hfirst).trans
      ArithmeticFunction.moebius_apply_one
  have hzero : values 0 = 0 :=
    (hbase 0 (Nat.zero_le _)).trans (by simp only [mobiusPrefix, Finset.Ioc_self, Finset.sum_empty])
  have hall :
    ∀ j ≤ count,
      ∀ n,
        edge 0 < n →
          n ≤ edge j → factorFlag limit fact n (factor n) (mobiusFromPrefix values) = true := by
    intro j
    induction j with
    | zero =>
      intro _ n hn hle
      exact False.elim ((not_lt_of_ge hle) hn)
    | succ j ih =>
      intro hj n hn hle
      by_cases h : n ≤ edge j
      · exact ih (Nat.le_of_succ_le hj) n hn h
      have hlt := lt_of_not_ge h
      have he : edge j + 1 + (n - (edge j + 1)) = n := Nat.add_sub_of_le (Nat.succ_le_of_lt hlt)
      have hidx : n - (edge j + 1) < edge (j + 1) - edge j := by
        rw [Nat.sub_succ]
        exact
          (Nat.sub_lt (Nat.sub_pos_of_lt hlt) (by decide : 0 < 1)).trans_le
            (Nat.sub_le_sub_right hle _)
      have hs := List.all_eq_true.mp (hcheck j hj) _ (List.mem_range.mpr hidx)
      exact he ▸ hs
  refine mobius_prefix_of_small_checks (mobiusFromPrefix values) values ?_ hzero ?_
  · apply
      moebius_of_tail_factors (start := edge 0) _
        (fun _ hn hb ↦ mobius_from_prefix_eq values hbase hn hb)
    intro n hn hb
    have hs := hall count le_rfl n hn hb
    rw [hfact] at hs
    exact factor_flag_step (hb.trans_lt hbound) hμone hs
  · intro n _
    rw [mobiusFromPrefix, Nat.add_sub_cancel, add_sub_cancel]

/-- Read a floor quotient from a dense table through an explicit cutoff
and otherwise use its recovered denominator in the sparse table. -/
@[expose]
public def floorQuotientLookupTo (n base : ℕ) (small large : ℕ → ℤ) (x : ℕ) : ℤ :=
  if x ≤ base then small x else large (n / x)

/-- Above any cutoff at least the square root, the sparse entry is
indexed by the original denominator. -/
public theorem floor_quotient_lookup_to {n base i : ℕ} (hb : n.sqrt ≤ base) (hi : 0 < i)
    (small large : ℕ → ℤ) :
    floorQuotientLookupTo n base small large (n / i) =
      if n / i ≤ base then small (n / i) else large i := by
  by_cases h : n / i ≤ base
  · simp only [floorQuotientLookupTo, ite_eq_left h]
  · simp only [floorQuotientLookupTo, ite_eq_right h,
      (floor_quotient_large_slot hi (hb.trans_lt (lt_of_not_ge h))).2]

/-- The extended dense table supplies all remaining small lookups. Exact
recurrence certificates are needed only through the last denominator
whose quotient exceeds the dense cutoff. -/
public theorem mobius_prefix_of_extended_rows {n base : ℕ} (hb : n.sqrt ≤ base)
    (small large : ℕ → ℤ) (hsmall : ∀ x ≤ base, small x = mobiusPrefix x)
    (hrows :
      ∀ i,
        2 ≤ i →
          i ≤ n / (base + 1) →
          large i =
            mertensQuotientRow (floorQuotientLookupTo n base small large) (mobiusFromPrefix small)
              (n / i)) :
    ∀ i, 2 ≤ i → floorQuotientLookupTo n base small large (n / i) = mobiusPrefix (n / i) := by
  apply mobius_prefix_of_sparse_rows (base := base) _ (mobiusFromPrefix small)
  · exact fun m hm hmb ↦ mobius_from_prefix_eq small hsmall hm (hmb.trans hb)
  · intro i _ hi
    rw [floorQuotientLookupTo, ite_eq_left hi, hsmall _ hi]
  · intro i hi hx
    have hp := (by decide : 0 < 2).trans_le hi
    have hle :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos base)).mpr
        ((Nat.mul_comm i (base + 1)).trans_le
          ((Nat.le_div_iff_mul_le hp).mp (Nat.succ_le_of_lt hx)))
    rw [floor_quotient_lookup_to hb hp, ite_eq_right (not_le_of_gt hx)]
    exact hrows i hi hle

/-- Multiplying the denominators selects the sparse table exactly when the
resulting quotient is above the extended dense cutoff. -/
private theorem extended_lookup_product {n base i d : ℕ} (hb : n.sqrt ≤ base) (hi : 0 < i)
    (hd : 0 < d) (small large : ℕ → ℤ) :
    (if i * d ≤ n / (base + 1) then large (i * d) else small (n / i / d)) =
      floorQuotientLookupTo n base small large (n / i / d) := by
  have hp := Nat.mul_pos hi hd
  have hiff : i * d ≤ n / (base + 1) ↔ base < n / (i * d) := by
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le (Nat.succ_pos base), Nat.le_div_iff_mul_le hp,
      Nat.mul_comm]
  rw [Nat.div_div_eq_div_mul, floor_quotient_lookup_to hb hp]
  by_cases h : i * d ≤ n / (base + 1)
  · rw [ite_eq_left h, ite_eq_right (not_le_of_gt (hiff.mp h))]
  · rw [ite_eq_right h, ite_eq_left (le_of_not_gt (h ∘ hiff.mpr))]

/-- Verified row blocks at the extended cutoff give the executable
recurrence at a positive row argument. The block evaluator indexes the
sparse table by multiplying denominators. -/
public theorem mertens_extended_row_of_blocks {n base i k count : ℕ} (hb : n.sqrt ≤ base)
    (hi : 0 < i) (hx : 0 < n / i) (hk : k = (n / i).sqrt) (edge : ℕ → ℕ) (hzero : edge 0 = 0)
    (hmono : Monotone edge) (hend : edge count = k) (small large mu : ℕ → ℤ) :
    mertensQuotientRow (floorQuotientLookupTo n base small large) mu (n / i) =
      1 -
        ∑ j ∈ Finset.range count,
          mertensRowPart n (n / (base + 1)) i k (edge j) (edge (j + 1)) small large mu := by
  rw [mertens_row_part_blocks edge hzero hmono hend]
  subst k
  have hpos : 1 ≤ (n / i).sqrt := Nat.sqrt_pos.mpr hx
  have hr := mertens_row_mu_le_sqrt (n / i)
  simp only [mertensQuotientRow, mertensRowPart, max_eq_left (Nat.zero_le 1), min_self,
    max_eq_right hpos, min_eq_right hr, sum_ioc_eq, ← sub_sub]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro d hd
    exact
      (extended_lookup_product hb hi ((by decide : 0 < 1).trans (Finset.mem_Ioc.mp hd).1) small
          large).symm
  · apply Finset.sum_congr rfl
    intro m _
    by_cases hm : mu m = 0
    · rw [ite_eq_left hm, hm, mul_zero]
    · rw [ite_eq_right hm]

/-- On a logarithm block whose quotients stay in the extended dense
table, no large-table lookup or recurrence is required. -/
public theorem psi_quotient_part_of_dense_table {n k a b base : ℕ} (hk : k ≤ base)
    (hend : n / (a + 1) ≤ base) (small : ℕ → ℤ) (hsmall : ∀ m ≤ base, small m = mobiusPrefix m) :
    psiQuotientPart n k a b small = psiQuotientPart n k a b mobiusPrefix := by
  apply psi_quotient_part_congr
  intro m hm
  have ha := Nat.succ_le_of_lt (Finset.mem_Ioc.mp hm).1
  rw [hsmall k hk, hsmall _ ((Nat.div_le_div_left ha (Nat.succ_pos _)).trans hend)]

/-- Evaluate a sparse logarithm block directly at its denominator indices.
The subtracted value at the split point is supplied once for the block. -/
public def psiIndexedQuotientPart (a b : ℕ) (atSplit : ℤ) (large : ℕ → ℤ) : ℤ :=
  sumIoc a b (fun m ↦ signedLowerTick (large m - atSplit) (mobiusLogTicks m))

/-- A block wholly above the dense quotient cutoff can be evaluated
without recovering a denominator by division at each term. -/
public theorem psi_indexed_quotient_part_eq {n k a b base : ℕ} (hs : n.sqrt ≤ base) (hk : k ≤ base)
    (hb : b ≤ n / (base + 1)) (small large : ℕ → ℤ) :
    psiQuotientPart n k a b (floorQuotientLookupTo n base small large) =
      psiIndexedQuotientPart a b (small k) large := by
  rw [psiQuotientPart, psiIndexedQuotientPart, sum_ioc_eq, sum_ioc_eq]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' := Finset.mem_Ioc.mp hm
  have hp := (Nat.zero_le a).trans_lt hm'.1
  have hc := hm'.2.trans hb
  have hlarge : base < n / m :=
    (Nat.le_div_iff_mul_le hp).mpr
      ((Nat.mul_comm (base + 1) m).trans_le ((Nat.le_div_iff_mul_le (Nat.succ_pos base)).mp hc))
  rw [floor_quotient_lookup_to hs hp, ite_eq_right (not_le_of_gt hlarge), floorQuotientLookupTo,
    ite_eq_left hk]

/-- Split the Chebyshev anchor into an exact factorial contribution,
the logarithm terms with sparse quotients, and the logarithm terms
whose quotients lie within the certified dense table. -/
public theorem psi_mobius_ticks_extended_split {n k base : ℕ} (hb : n.sqrt ≤ base) (hk : k ≤ base)
    (hcut : 1 ≤ n / (base + 1)) (small large : ℕ → ℤ)
    (hsmall : ∀ m ≤ base, small m = mobiusPrefix m)
    (hrows :
      ∀ i,
        2 ≤ i →
          i ≤ n / (base + 1) →
          large i =
            mertensQuotientRow (floorQuotientLookupTo n base small large) (mobiusFromPrefix small)
              (n / i)) :
    psiMobiusLowerTicks n k =
      psiFactorialPart n 0 k ArithmeticFunction.moebius +
        psiIndexedQuotientPart 1 (n / (base + 1)) (small k) large +
        psiQuotientPart n k (n / (base + 1)) (n / (k + 1)) mobiusPrefix := by
  let values := floorQuotientLookupTo n base small large
  have hquot := mobius_prefix_of_extended_rows hb small large hsmall hrows
  have hk' : values k = mobiusPrefix k := by
    simp only [values, floorQuotientLookupTo, ite_eq_left hk, hsmall k hk]
  rw [psi_mobius_ticks_eq_sparse ArithmeticFunction.moebius values (fun _ _ _ ↦ rfl) hquot hk', ←
    psi_factorial_part_eq]
  have hmid : n / (base + 1) ≤ n / (k + 1) :=
    Nat.div_le_div_left (Nat.succ_le_succ hk) (Nat.succ_pos k)
  have htail :
    psiQuotientPart n k (n / (base + 1)) (n / (k + 1)) values =
      psiQuotientPart n k (n / (base + 1)) (n / (k + 1)) mobiusPrefix := by
    apply psi_quotient_part_congr
    intro i hi
    have he : values (n / i) = mobiusPrefix (n / i) :=
      hquot i (hcut.trans_lt (Finset.mem_Ioc.mp hi).1)
    rw [he, hk']
  have hjoin :
    psiQuotientTicks n k values =
      psiQuotientPart n k 1 (n / (base + 1)) values +
        psiQuotientPart n k (n / (base + 1)) (n / (k + 1)) values := by
    simp only [psiQuotientTicks, psiQuotientPart, sum_ioc_eq,
      Finset.sum_Ioc_consecutive _ hcut hmid]
  have hindexed :
    psiQuotientPart n k 1 (n / (base + 1)) values =
      psiIndexedQuotientPart 1 (n / (base + 1)) (small k) large :=
    psi_indexed_quotient_part_eq hb hk le_rfl small large
  rw [hjoin, htail, hindexed, ← add_assoc]

end PseudoPrime.AnalyticNumberTheory.Arithmetic
