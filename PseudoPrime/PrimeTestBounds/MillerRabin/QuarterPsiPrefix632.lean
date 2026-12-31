/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighJoin3500To41539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighJoin41539To81539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch81539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch86539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch91539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.Band3500
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.SignedWalkChunks

/-! # Shared signed Chebyshev bounds for the five comparisons through logarithm 632 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The certified state at the beginning of the local signed walk.
Its Mangoldt sums include all indices strictly below 96539. -/
private def signedStart632 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨96539, 96648815437795990, 96649678592660318, 354688711387439, 354692955040586⟩

/-- Fixed-point lower bounds for the five comparisons, relaxed by at most 0.011 to
reuse the existing certified prefix. At a fractional shared endpoint the
stricter adjacent bound governs the unit interval containing that endpoint. -/
private def signedTicks632 (n : ℕ) : ℤ :=
  if n < 97969 then -1000000000000000
  else
    if n ≤ 98344 then -28592000000000
    else
      if n ≤ 98596 then -20120000000000
      else
        if n ≤ 98878 then -23674500000000 else if n < 99225 then -9170000000000 else 10585000000000

/-- Stored cursor after the first 1 chunks of the signed walk. -/
private def signed632Cursor1 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨96795, 96895618042069675, 96896481674294756, 360428500299017, 360433009057783⟩

/-- Stored cursor after the first 2 chunks of the signed walk. -/
private def signed632Cursor2 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨97051, 97159696037087201, 97160560225779230, 360428500299017, 360433009057783⟩

/-- Stored cursor after the first 3 chunks of the signed walk. -/
private def signed632Cursor3 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨97307, 97377898964622323, 97378764041863017, 360428500299017, 360433009057783⟩

/-- Stored cursor after the first 4 chunks of the signed walk. -/
private def signed632Cursor4 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨97563, 97630614946310994, 97631481720958423, 360428500299017, 360433009057783⟩

/-- Stored cursor after the first 5 chunks of the signed walk. -/
private def signed632Cursor5 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨97819, 97837424403471931, 97838293144540111, 360428500299017, 360433009057783⟩

/-- Stored cursor after the first 6 chunks of the signed walk. -/
private def signed632Cursor6 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨98075, 98118979082100018, 98119851470379936, 366174703478599, 366179217373799⟩

/-- Stored cursor after the first 7 chunks of the signed walk. -/
private def signed632Cursor7 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨98331, 98337384441974897, 98338259892595527, 366174703478599, 366179217373799⟩

/-- Stored cursor after the first 8 chunks of the signed walk. -/
private def signed632Cursor8 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨98587, 98601824959791850, 98602700444829557, 366174703478599, 366179217373799⟩

/-- Stored cursor after the first 9 chunks of the signed walk. -/
private def signed632Cursor9 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨98843, 98831824696868701, 98832700361209750, 366174703478599, 366179217373799⟩

/-- Stored cursor after the first 10 chunks of the signed walk. -/
private def signed632Cursor10 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨99099, 99142391030475631, 99143267300528412, 366174703478599, 366179217373799⟩

/-- Stored cursor after the first 11 chunks of the signed walk. -/
private def signed632Cursor11 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨99355, 99395500767340700, 99396377977182691, 366174703478599, 366179217373799⟩

/-- Stored cursor after the first 12 chunks of the signed walk. -/
private def signed632Cursor12 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨99611, 99648671052943411, 99649549851753637, 366174703478599, 366179217373799⟩

/-- Check the signed floors in chunk 1 and its supplied next cursor, if any. -/
private theorem signed632_chunk_0 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632
        (fun s ↦ decide (s = signed632Cursor1)) 256 signedStart632 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 2 and its supplied next cursor, if any. -/
private theorem signed632_chunk_1 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632
        (fun s ↦ decide (s = signed632Cursor2)) 256 signed632Cursor1 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 3 and its supplied next cursor, if any. -/
private theorem signed632_chunk_2 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632
        (fun s ↦ decide (s = signed632Cursor3)) 256 signed632Cursor2 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 4 and its supplied next cursor, if any. -/
private theorem signed632_chunk_3 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632
        (fun s ↦ decide (s = signed632Cursor4)) 256 signed632Cursor3 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 5 and its supplied next cursor, if any. -/
private theorem signed632_chunk_4 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632
        (fun s ↦ decide (s = signed632Cursor5)) 256 signed632Cursor4 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 6 and its supplied next cursor, if any. -/
private theorem signed632_chunk_5 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632
        (fun s ↦ decide (s = signed632Cursor6)) 256 signed632Cursor5 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 7 and its supplied next cursor, if any. -/
private theorem signed632_chunk_6 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632
        (fun s ↦ decide (s = signed632Cursor7)) 256 signed632Cursor6 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 8 and its supplied next cursor, if any. -/
private theorem signed632_chunk_7 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632
        (fun s ↦ decide (s = signed632Cursor8)) 256 signed632Cursor7 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 9 and its supplied next cursor, if any. -/
private theorem signed632_chunk_8 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632
        (fun s ↦ decide (s = signed632Cursor9)) 256 signed632Cursor8 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 10 and its supplied next cursor, if any. -/
private theorem signed632_chunk_9 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632
        (fun s ↦ decide (s = signed632Cursor10)) 256 signed632Cursor9 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 11 and its supplied next cursor, if any. -/
private theorem signed632_chunk_10 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632
        (fun s ↦ decide (s = signed632Cursor11)) 256 signed632Cursor10 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 12 and its supplied next cursor, if any. -/
private theorem signed632_chunk_11 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632
        (fun s ↦ decide (s = signed632Cursor12)) 256 signed632Cursor11 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 13 and its supplied next cursor, if any. -/
private theorem signed632_chunk_12 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 246
        signed632Cursor12 =
      true := by
  decide +kernel

/-- Join the checked signed chunks from checkpoint 11. -/
private theorem signed632_from_11 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 502
        signed632Cursor11 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 (s :=
      signed632Cursor11) (t := signed632Cursor12) (m := 256) (n := 246) signed632_chunk_11
      signed632_chunk_12

/-- Join the checked signed chunks from checkpoint 10. -/
private theorem signed632_from_10 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 758
        signed632Cursor10 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 (s :=
      signed632Cursor10) (t := signed632Cursor11) (m := 256) (n := 502) signed632_chunk_10
      signed632_from_11

/-- Join the checked signed chunks from checkpoint 9. -/
private theorem signed632_from_9 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 1014
        signed632Cursor9 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 (s :=
      signed632Cursor9) (t := signed632Cursor10) (m := 256) (n := 758) signed632_chunk_9
      signed632_from_10

/-- Join the checked signed chunks from checkpoint 8. -/
private theorem signed632_from_8 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 1270
        signed632Cursor8 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 (s :=
      signed632Cursor8) (t := signed632Cursor9) (m := 256) (n := 1014) signed632_chunk_8
      signed632_from_9

/-- Join the checked signed chunks from checkpoint 7. -/
private theorem signed632_from_7 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 1526
        signed632Cursor7 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 (s :=
      signed632Cursor7) (t := signed632Cursor8) (m := 256) (n := 1270) signed632_chunk_7
      signed632_from_8

/-- Join the checked signed chunks from checkpoint 6. -/
private theorem signed632_from_6 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 1782
        signed632Cursor6 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 (s :=
      signed632Cursor6) (t := signed632Cursor7) (m := 256) (n := 1526) signed632_chunk_6
      signed632_from_7

/-- Join the checked signed chunks from checkpoint 5. -/
private theorem signed632_from_5 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 2038
        signed632Cursor5 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 (s :=
      signed632Cursor5) (t := signed632Cursor6) (m := 256) (n := 1782) signed632_chunk_5
      signed632_from_6

/-- Join the checked signed chunks from checkpoint 4. -/
private theorem signed632_from_4 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 2294
        signed632Cursor4 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 (s :=
      signed632Cursor4) (t := signed632Cursor5) (m := 256) (n := 2038) signed632_chunk_4
      signed632_from_5

/-- Join the checked signed chunks from checkpoint 3. -/
private theorem signed632_from_3 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 2550
        signed632Cursor3 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 (s :=
      signed632Cursor3) (t := signed632Cursor4) (m := 256) (n := 2294) signed632_chunk_3
      signed632_from_4

/-- Join the checked signed chunks from checkpoint 2. -/
private theorem signed632_from_2 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 2806
        signed632Cursor2 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 (s :=
      signed632Cursor2) (t := signed632Cursor3) (m := 256) (n := 2550) signed632_chunk_2
      signed632_from_3

/-- Join the checked signed chunks from checkpoint 1. -/
private theorem signed632_from_1 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 3062
        signed632Cursor1 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 (s :=
      signed632Cursor1) (t := signed632Cursor2) (m := 256) (n := 2806) signed632_chunk_1
      signed632_from_2

/-- One calculation certifies the five signed bounds with a shared running sum. -/
private theorem signed632_check :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 3318
        signedStart632 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 99857) signedTicks632 (s := signedStart632)
      (t := signed632Cursor1) (m := 256) (n := 3062) signed632_chunk_0 signed632_from_1

/-- The existing joint estimates supply the initial certified scalar state. -/
private theorem signed632_start_valid :
    AnalyticNumberTheory.JointChebyshev.Valid signedStart632 := by
  have h₁ :=
    (AnalyticNumberTheory.JointChebyshev.joined3500To41539
        AnalyticNumberTheory.JointChebyshev.prefix3500.1).1
  have h₂ := (AnalyticNumberTheory.JointChebyshev.joined41539To81539 h₁).1
  have h₃ := (AnalyticNumberTheory.JointChebyshev.batch81539 h₂).1
  have h₄ := (AnalyticNumberTheory.JointChebyshev.batch86539 h₃).1
  exact (AnalyticNumberTheory.JointChebyshev.batch91539 h₄).1

/-- At a real argument in the squared-radius range, the ceiling selects
the certified unit interval and hence the lower bound in ticks. -/
private theorem signed632_of_ceil {x : ℝ} (hl : 97969 ≤ x) (hu : x ≤ 99856) :
    (signedTicks632 ⌈x⌉₊ : ℝ) / AnalyticNumberTheory.JointChebyshev.scale ≤
      Chebyshev.psi x - x := by
  have hn : (96539 : ℕ) ≤ ⌈x⌉₊ :=
    Nat.cast_le.mp ((show (96539 : ℝ) ≤ 97969 by norm_num only).trans (hl.trans (Nat.le_ceil x)))
  have hm : ⌈x⌉₊ ≤ 99856 := Nat.ceil_le.mpr hu
  have hx : ((⌈x⌉₊ - 1 : ℕ) : ℝ) ≤ x :=
    (Nat.cast_le.mpr (Nat.sub_le_of_le_add (Nat.ceil_le_floor_add_one x))).trans
      (Nat.floor_le (by linarith only [hl]))
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_sound signedTicks632 3318 signedStart632
      signed632_start_valid (by decide) (by decide) (by decide) signed632_check _ hn
      (hm.trans_lt (by decide : 99856 < 99857)) x hx (Nat.le_ceil x)

/-- The signed Chebyshev lower bound for radii from 313 to 1568 / 5. -/
theorem quarter_psi_signed_3136 {r : ℝ} (hl : 313 ≤ r) (hu : r ≤ 1568 / 5) :
    -28.592 ≤ Chebyshev.psi (r ^ 2) - r ^ 2 := by
  have hxl := pow_le_pow_left₀ (by norm_num only : 0 ≤ (313 : ℝ)) hl 2
  have hxu := pow_le_pow_left₀ (by linarith only [hl] : 0 ≤ r) hu 2
  have hs := signed632_of_ceil (x := r ^ 2) (by linarith only [hxl]) (by linarith only [hxu])
  apply le_trans _ hs
  let n := ⌈r ^ 2⌉₊
  change -28.592 ≤ (signedTicks632 n : ℝ) / AnalyticNumberTheory.JointChebyshev.scale
  have hn : 97969 ≤ n := by
    exact Nat.cast_le.mp ((by linarith only [hxl] : (97969 : ℝ) ≤ r ^ 2).trans (Nat.le_ceil _))
  have hm : n ≤ 98345 :=
    Nat.ceil_le.mpr
      (by
        norm_num only [Nat.cast_ofNat]
        linarith only [hxu])
  by_cases h : n ≤ 98344
  · simp only [signedTicks632, ite_eq_right (not_lt_of_ge hn), ite_eq_left h]
    norm_num only [AnalyticNumberTheory.JointChebyshev.scale]
  · have h' : n ≤ 98596 := hm.trans (by decide)
    simp only [signedTicks632, ite_eq_right (not_lt_of_ge hn), ite_eq_right h, ite_eq_left h']
    norm_num only [AnalyticNumberTheory.JointChebyshev.scale]

/-- The signed Chebyshev lower bound for radii from 1568 / 5 to 314. -/
theorem quarter_psi_signed_314 {r : ℝ} (hl : 1568 / 5 ≤ r) (hu : r ≤ 314) :
    -20.120 ≤ Chebyshev.psi (r ^ 2) - r ^ 2 := by
  have hxl := pow_le_pow_left₀ (by norm_num only : 0 ≤ (1568 / 5 : ℝ)) hl 2
  have hxu := pow_le_pow_left₀ (by linarith only [hl] : 0 ≤ r) hu 2
  have hs := signed632_of_ceil (x := r ^ 2) (by linarith only [hxl]) (by linarith only [hxu])
  apply le_trans _ hs
  let n := ⌈r ^ 2⌉₊
  change -20.120 ≤ (signedTicks632 n : ℝ) / AnalyticNumberTheory.JointChebyshev.scale
  have hn : 98345 ≤ n := by
    exact
      Nat.succ_le_of_lt
        (lt_of_not_ge
          (fun h ↦
            (not_le_of_gt (by linarith only [hxl] : (98344 : ℝ) < r ^ 2)) (Nat.ceil_le.mp h)))
  have hm : n ≤ 98596 :=
    Nat.ceil_le.mpr
      (by
        norm_num only [Nat.cast_ofNat]
        linarith only [hxu])
  have h' : ¬n ≤ 98344 := not_le_of_gt (lt_of_lt_of_le (by decide) hn)
  have h₀ : ¬n < 97969 := not_lt_of_ge ((by decide : 97969 ≤ 98345).trans hn)
  simp only [signedTicks632, ite_eq_right h₀, ite_eq_right h', ite_eq_left hm]
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale]

/-- The signed Chebyshev lower bound for radii from 314 to 6289 / 20. -/
theorem quarter_psi_signed_31445 {r : ℝ} (hl : 314 ≤ r) (hu : r ≤ 6289 / 20) :
    -23.6745 ≤ Chebyshev.psi (r ^ 2) - r ^ 2 := by
  have hxl := pow_le_pow_left₀ (by norm_num only : 0 ≤ (314 : ℝ)) hl 2
  have hxu := pow_le_pow_left₀ (by linarith only [hl] : 0 ≤ r) hu 2
  have hs := signed632_of_ceil (x := r ^ 2) (by linarith only [hxl]) (by linarith only [hxu])
  apply le_trans _ hs
  let n := ⌈r ^ 2⌉₊
  change -23.6745 ≤ (signedTicks632 n : ℝ) / AnalyticNumberTheory.JointChebyshev.scale
  have hn : 98596 ≤ n := by
    exact Nat.cast_le.mp ((by linarith only [hxl] : (98596 : ℝ) ≤ r ^ 2).trans (Nat.le_ceil _))
  have hm : n ≤ 98879 :=
    Nat.ceil_le.mpr
      (by
        norm_num only [Nat.cast_ofNat]
        linarith only [hxu])
  have h₀ : ¬n < 97969 := not_lt_of_ge ((by decide : 97969 ≤ 98596).trans hn)
  have h₁ : ¬n ≤ 98344 := not_le_of_gt ((by decide : 98344 < 98596).trans_le hn)
  by_cases h₂ : n ≤ 98596
  · simp only [signedTicks632, ite_eq_right h₀, ite_eq_right h₁, ite_eq_left h₂]
    norm_num only [AnalyticNumberTheory.JointChebyshev.scale]
  · by_cases h₃ : n ≤ 98878
    · simp only [signedTicks632, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₂, ite_eq_left h₃]
      norm_num only [AnalyticNumberTheory.JointChebyshev.scale]
    · have h₄ : n < 99225 := hm.trans_lt (by decide)
      simp only [signedTicks632, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃,
        ite_eq_left h₄]
      norm_num only [AnalyticNumberTheory.JointChebyshev.scale]

/-- The signed Chebyshev lower bound for radii from 6289 / 20 to 315. -/
theorem quarter_psi_signed_315 {r : ℝ} (hl : 6289 / 20 ≤ r) (hu : r ≤ 315) :
    -9.170 ≤ Chebyshev.psi (r ^ 2) - r ^ 2 := by
  have hxl := pow_le_pow_left₀ (by norm_num only : 0 ≤ (6289 / 20 : ℝ)) hl 2
  have hxu := pow_le_pow_left₀ (by linarith only [hl] : 0 ≤ r) hu 2
  have hs := signed632_of_ceil (x := r ^ 2) (by linarith only [hxl]) (by linarith only [hxu])
  apply le_trans _ hs
  let n := ⌈r ^ 2⌉₊
  change -9.170 ≤ (signedTicks632 n : ℝ) / AnalyticNumberTheory.JointChebyshev.scale
  have hn : 98879 ≤ n := by
    exact
      Nat.succ_le_of_lt
        (lt_of_not_ge
          (fun h ↦
            (not_le_of_gt (by linarith only [hxl] : (98878 : ℝ) < r ^ 2)) (Nat.ceil_le.mp h)))
  have h₀ : ¬n < 97969 := not_lt_of_ge ((by decide : 97969 ≤ 98879).trans hn)
  have h₁ : ¬n ≤ 98344 := not_le_of_gt ((by decide : 98344 < 98879).trans_le hn)
  have h₂ : ¬n ≤ 98596 := not_le_of_gt ((by decide : 98596 < 98879).trans_le hn)
  have h₃ : ¬n ≤ 98878 := not_le_of_gt ((by decide : 98878 < 98879).trans_le hn)
  by_cases h₄ : n < 99225
  · simp only [signedTicks632, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃,
      ite_eq_left h₄]
    norm_num only [AnalyticNumberTheory.JointChebyshev.scale]
  · simp only [signedTicks632, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃,
      ite_eq_right h₄]
    norm_num only [AnalyticNumberTheory.JointChebyshev.scale]

/-- The signed Chebyshev lower bound for radii from 315 to 316. -/
theorem quarter_psi_signed_316 {r : ℝ} (hl : 315 ≤ r) (hu : r ≤ 316) :
    10.585 ≤ Chebyshev.psi (r ^ 2) - r ^ 2 := by
  have hxl := pow_le_pow_left₀ (by norm_num only : 0 ≤ (315 : ℝ)) hl 2
  have hxu := pow_le_pow_left₀ (by linarith only [hl] : 0 ≤ r) hu 2
  have hs := signed632_of_ceil (x := r ^ 2) (by linarith only [hxl]) (by linarith only [hxu])
  apply le_trans _ hs
  let n := ⌈r ^ 2⌉₊
  change 10.585 ≤ (signedTicks632 n : ℝ) / AnalyticNumberTheory.JointChebyshev.scale
  have hn : 99225 ≤ n := by
    exact Nat.cast_le.mp ((by linarith only [hxl] : (99225 : ℝ) ≤ r ^ 2).trans (Nat.le_ceil _))
  have h₀ : ¬n < 97969 := not_lt_of_ge ((by decide : 97969 ≤ 99225).trans hn)
  have h₁ : ¬n ≤ 98344 := not_le_of_gt ((by decide : 98344 < 99225).trans_le hn)
  have h₂ : ¬n ≤ 98596 := not_le_of_gt ((by decide : 98596 < 99225).trans_le hn)
  have h₃ : ¬n ≤ 98878 := not_le_of_gt ((by decide : 98878 < 99225).trans_le hn)
  simp only [signedTicks632, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃,
    ite_eq_right (not_lt_of_ge hn)]
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale]

end PseudoPrime.PrimeTestBounds.MillerRabin
