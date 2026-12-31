/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SignedWalk
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.Band3500
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighJoin3500To41539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighJoin41539To81539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighJoin81539To121539
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.SignedWalk
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.GcdStep
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.SignedWalkChunks

/-! # Signed Chebyshev bounds at the quarter-square and Gaussian join -/

public section

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

private def bridgeStart : Edge :=
  ⟨106539, 106549429284512030, 106550353297655247, 375783751498545, 375788393804346⟩

private theorem bridge_start_valid : Valid bridgeStart := by
  have h := (joined41539To81539 (joined3500To41539 prefix3500.1).1).1
  exact (batch101539 (batch96539 (batch91539 (batch86539 (batch81539 h).1).1).1).1).1

private def bridgeLower (n : ℕ) : ℤ :=
  if 109958 ≤ n then -6000000000000
  else
    if 108901 ≤ n then -51708000000000
    else
      if 108242 ≤ n then -88894000000000
      else if 107585 ≤ n then -84645000000000 else -1000000000000000

/-- The checked cursor after block 1 of the bridgeStart walk. -/
private def bridgeStartCursor1 : Edge :=
  ⟨106795, 106850447736131209, 106851371795436483, 375783751498545, 375788393804346⟩

/-- The checked cursor after block 2 of the bridgeStart walk. -/
private def bridgeStartCursor2 : Edge :=
  ⟨107051, 107082043856994745, 107082968075973639, 375783751498545, 375788393804346⟩

/-- The checked cursor after block 3 of the bridgeStart walk. -/
private def bridgeStartCursor3 : Edge :=
  ⟨107307, 107336849367518476, 107337774018368600, 375783751498545, 375788393804346⟩

/-- The checked cursor after block 4 of the bridgeStart walk. -/
private def bridgeStartCursor4 : Edge :=
  ⟨107563, 107499030727898741, 107499955894161676, 375783751498545, 375788393804346⟩

/-- The checked cursor after block 5 of the bridgeStart walk. -/
private def bridgeStartCursor5 : Edge :=
  ⟨107819, 107742356693979657, 107743283169990717, 375783751498545, 375788393804346⟩

/-- The checked cursor after block 6 of the bridgeStart walk. -/
private def bridgeStartCursor6 : Edge :=
  ⟨108075, 108020500144518484, 108021428826076412, 375783751498545, 375788393804346⟩

/-- The checked cursor after block 7 of the bridgeStart walk. -/
private def bridgeStartCursor7 : Edge :=
  ⟨108331, 108298701140097793, 108299632888111626, 375783751498545, 375788393804346⟩

/-- The checked cursor after block 8 of the bridgeStart walk. -/
private def bridgeStartCursor8 : Edge :=
  ⟨108587, 108553772473457249, 108554707410971455, 375783751498545, 375788393804346⟩

/-- The checked cursor after block 9 of the bridgeStart walk. -/
private def bridgeStartCursor9 : Edge :=
  ⟨108843, 108774107856180702, 108775042824861413, 375783751498545, 375788393804346⟩

/-- The checked cursor after block 10 of the bridgeStart walk. -/
private def bridgeStartCursor10 : Edge :=
  ⟨109099, 109075673980407404, 109076609141066463, 375783751498545, 375788393804346⟩

/-- The checked cursor after block 11 of the bridgeStart walk. -/
private def bridgeStartCursor11 : Edge :=
  ⟨109355, 109330896386326561, 109331831964910867, 375783751498545, 375788393804346⟩

/-- The checked cursor after block 12 of the bridgeStart walk. -/
private def bridgeStartCursor12 : Edge :=
  ⟨109611, 109649992869268955, 109650929500329275, 381585869620603, 381590553754195⟩

/-- The checked cursor after block 13 of the bridgeStart walk. -/
private def bridgeStartCursor13 : Edge :=
  ⟨109867, 109893719505690821, 109894657455653095, 381585869620603, 381590553754195⟩

/-- The checked cursor after block 14 of the bridgeStart walk. -/
private def bridgeStartCursor14 : Edge :=
  ⟨110123, 110125880834406254, 110126820543193357, 381585869620603, 381590553754195⟩

/-- The checked cursor after block 15 of the bridgeStart walk. -/
private def bridgeStartCursor15 : Edge :=
  ⟨110125, 110125880834406254, 110126820543193357, 381585869620603, 381590553754195⟩

/-- Check the floors and endpoint of this block. -/
private theorem bridgeStart_block0 :
    signedWalkEnd (gcdStep 106539 110125) bridgeLower (fun t ↦ decide (t = bridgeStartCursor1)) 256
        bridgeStart =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem bridgeStart_block1 :
    signedWalkEnd (gcdStep 106539 110125) bridgeLower (fun t ↦ decide (t = bridgeStartCursor2)) 256
        bridgeStartCursor1 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem bridgeStart_block2 :
    signedWalkEnd (gcdStep 106539 110125) bridgeLower (fun t ↦ decide (t = bridgeStartCursor3)) 256
        bridgeStartCursor2 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem bridgeStart_block3 :
    signedWalkEnd (gcdStep 106539 110125) bridgeLower (fun t ↦ decide (t = bridgeStartCursor4)) 256
        bridgeStartCursor3 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem bridgeStart_block4 :
    signedWalkEnd (gcdStep 106539 110125) bridgeLower (fun t ↦ decide (t = bridgeStartCursor5)) 256
        bridgeStartCursor4 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem bridgeStart_block5 :
    signedWalkEnd (gcdStep 106539 110125) bridgeLower (fun t ↦ decide (t = bridgeStartCursor6)) 256
        bridgeStartCursor5 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem bridgeStart_block6 :
    signedWalkEnd (gcdStep 106539 110125) bridgeLower (fun t ↦ decide (t = bridgeStartCursor7)) 256
        bridgeStartCursor6 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem bridgeStart_block7 :
    signedWalkEnd (gcdStep 106539 110125) bridgeLower (fun t ↦ decide (t = bridgeStartCursor8)) 256
        bridgeStartCursor7 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem bridgeStart_block8 :
    signedWalkEnd (gcdStep 106539 110125) bridgeLower (fun t ↦ decide (t = bridgeStartCursor9)) 256
        bridgeStartCursor8 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem bridgeStart_block9 :
    signedWalkEnd (gcdStep 106539 110125) bridgeLower (fun t ↦ decide (t = bridgeStartCursor10)) 256
        bridgeStartCursor9 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem bridgeStart_block10 :
    signedWalkEnd (gcdStep 106539 110125) bridgeLower (fun t ↦ decide (t = bridgeStartCursor11)) 256
        bridgeStartCursor10 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem bridgeStart_block11 :
    signedWalkEnd (gcdStep 106539 110125) bridgeLower (fun t ↦ decide (t = bridgeStartCursor12)) 256
        bridgeStartCursor11 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem bridgeStart_block12 :
    signedWalkEnd (gcdStep 106539 110125) bridgeLower (fun t ↦ decide (t = bridgeStartCursor13)) 256
        bridgeStartCursor12 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem bridgeStart_block13 :
    signedWalkEnd (gcdStep 106539 110125) bridgeLower (fun t ↦ decide (t = bridgeStartCursor14)) 256
        bridgeStartCursor13 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem bridgeStart_block14 :
    signedWalkEnd (gcdStep 106539 110125) bridgeLower (fun t ↦ decide (t = bridgeStartCursor15)) 2
        bridgeStartCursor14 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

section

attribute [local irreducible] signedWalk

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem bridgeStart_from14 :
    signedWalk (gcdStep 106539 110125) bridgeLower 2 bridgeStartCursor14 = true := by
  have hz : signedWalk (gcdStep 106539 110125) bridgeLower 0 bridgeStartCursor15 = true := by
    rw [signedWalk]
  exact signed_walk_join_end (gcdStep 106539 110125) bridgeLower bridgeStart_block14 hz

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem bridgeStart_from13 :
    signedWalk (gcdStep 106539 110125) bridgeLower 258 bridgeStartCursor13 = true := by
  exact
    signed_walk_join_end (gcdStep 106539 110125) bridgeLower bridgeStart_block13 bridgeStart_from14

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem bridgeStart_from12 :
    signedWalk (gcdStep 106539 110125) bridgeLower 514 bridgeStartCursor12 = true := by
  exact
    signed_walk_join_end (gcdStep 106539 110125) bridgeLower bridgeStart_block12 bridgeStart_from13

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem bridgeStart_from11 :
    signedWalk (gcdStep 106539 110125) bridgeLower 770 bridgeStartCursor11 = true := by
  exact
    signed_walk_join_end (gcdStep 106539 110125) bridgeLower bridgeStart_block11 bridgeStart_from12

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem bridgeStart_from10 :
    signedWalk (gcdStep 106539 110125) bridgeLower 1026 bridgeStartCursor10 = true := by
  exact
    signed_walk_join_end (gcdStep 106539 110125) bridgeLower bridgeStart_block10 bridgeStart_from11

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem bridgeStart_from9 :
    signedWalk (gcdStep 106539 110125) bridgeLower 1282 bridgeStartCursor9 = true := by
  exact
    signed_walk_join_end (gcdStep 106539 110125) bridgeLower bridgeStart_block9 bridgeStart_from10

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem bridgeStart_from8 :
    signedWalk (gcdStep 106539 110125) bridgeLower 1538 bridgeStartCursor8 = true := by
  exact
    signed_walk_join_end (gcdStep 106539 110125) bridgeLower bridgeStart_block8 bridgeStart_from9

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem bridgeStart_from7 :
    signedWalk (gcdStep 106539 110125) bridgeLower 1794 bridgeStartCursor7 = true := by
  exact
    signed_walk_join_end (gcdStep 106539 110125) bridgeLower bridgeStart_block7 bridgeStart_from8

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem bridgeStart_from6 :
    signedWalk (gcdStep 106539 110125) bridgeLower 2050 bridgeStartCursor6 = true := by
  exact
    signed_walk_join_end (gcdStep 106539 110125) bridgeLower bridgeStart_block6 bridgeStart_from7

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem bridgeStart_from5 :
    signedWalk (gcdStep 106539 110125) bridgeLower 2306 bridgeStartCursor5 = true := by
  exact
    signed_walk_join_end (gcdStep 106539 110125) bridgeLower bridgeStart_block5 bridgeStart_from6

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem bridgeStart_from4 :
    signedWalk (gcdStep 106539 110125) bridgeLower 2562 bridgeStartCursor4 = true := by
  exact
    signed_walk_join_end (gcdStep 106539 110125) bridgeLower bridgeStart_block4 bridgeStart_from5

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem bridgeStart_from3 :
    signedWalk (gcdStep 106539 110125) bridgeLower 2818 bridgeStartCursor3 = true := by
  exact
    signed_walk_join_end (gcdStep 106539 110125) bridgeLower bridgeStart_block3 bridgeStart_from4

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem bridgeStart_from2 :
    signedWalk (gcdStep 106539 110125) bridgeLower 3074 bridgeStartCursor2 = true := by
  exact
    signed_walk_join_end (gcdStep 106539 110125) bridgeLower bridgeStart_block2 bridgeStart_from3

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem bridgeStart_from1 :
    signedWalk (gcdStep 106539 110125) bridgeLower 3330 bridgeStartCursor1 = true := by
  exact
    signed_walk_join_end (gcdStep 106539 110125) bridgeLower bridgeStart_block1 bridgeStart_from2

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem bridge_check :
    signedWalk (gcdStep 106539 110125) bridgeLower 3586 bridgeStart = true := by
  exact
    signed_walk_join_end (gcdStep 106539 110125) bridgeLower bridgeStart_block0 bridgeStart_from1

end

private theorem bridge_bound {n : ℕ} (hl : 107585 ≤ n) (hu : n ≤ 110124) {x : ℝ}
    (hx₁ : ((n - 1 : ℕ) : ℝ) ≤ x) (hx₂ : x ≤ (n : ℝ)) :
    (bridgeLower n : ℝ) / scale ≤ Chebyshev.psi x - x := by
  exact
    signed_walk_sound bridgeLower 3586 bridgeStart bridge_start_valid (by decide) (by decide)
      (by decide) bridge_check n ((by decide : bridgeStart.n ≤ 107585).trans hl)
      (Nat.lt_succ_of_le hu) x hx₁ hx₂

private theorem clipped_bridge_bound {a b : ℕ} (ha : 107585 ≤ a + 1) (hab : a < b) (hb : b ≤ 110124)
    {x : ℝ} (hl : (a : ℝ) ≤ x) (hu : x ≤ (b : ℝ)) :
    ∃ n ∈ Finset.Icc (a + 1) b, (bridgeLower n : ℝ) / scale ≤ Chebyshev.psi x - x := by
  have hx : 0 ≤ x := (Nat.cast_nonneg a).trans hl
  let n := min (⌊x⌋₊ + 1) b
  have hn₁ : a + 1 ≤ n := le_min (Nat.succ_le_succ (Nat.le_floor hl)) hab
  have hn₂ : n ≤ b := min_le_right _ _
  have hleft : ((n - 1 : ℕ) : ℝ) ≤ x := by
    have h : n - 1 ≤ ⌊x⌋₊ := Nat.sub_le_of_le_add (min_le_left _ _)
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le hx)
  have hright : x ≤ (n : ℝ) := by
    simpa only [n, Nat.cast_min, Nat.cast_add, Nat.cast_one] using
      le_min (Nat.lt_floor_add_one x).le hu
  exact ⟨n, Finset.mem_Icc.mpr ⟨hn₁, hn₂⟩, bridge_bound (ha.trans hn₁) (hn₂.trans hb) hleft hright⟩

/-- The signed lower bound on the first squared-radius interval. -/
theorem psi_quarter_bridge_658 {x : ℝ} (hl : 107584 ≤ x) (hu : x ≤ 108241) :
    -84.645 ≤ Chebyshev.psi x - x := by
  obtain ⟨n, hn, h⟩ :=
    clipped_bridge_bound (a := 107584) (b := 108241) (by decide) (by decide) (by decide) hl hu
  obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hn
  norm_num only [bridgeLower, ite_eq_right (hb.trans_lt (by decide : 108241 < 109958)).not_ge,
    ite_eq_right (hb.trans_lt (by decide : 108241 < 108901)).not_ge,
    ite_eq_right (hb.trans_lt (by decide : 108241 < 108242)).not_ge, ite_eq_left ha, scale,
    Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- The signed lower bound on the second squared-radius interval. -/
theorem psi_quarter_bridge_660 {x : ℝ} (hl : 108241 ≤ x) (hu : x ≤ 108900) :
    -88.894 ≤ Chebyshev.psi x - x := by
  obtain ⟨n, hn, h⟩ :=
    clipped_bridge_bound (a := 108241) (b := 108900) (by decide) (by decide) (by decide) hl hu
  obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hn
  norm_num only [bridgeLower, ite_eq_right (hb.trans_lt (by decide : 108900 < 109958)).not_ge,
    ite_eq_right (hb.trans_lt (by decide : 108900 < 108901)).not_ge, ite_eq_left ha, scale,
    Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- The signed lower bound on the last squared-radius interval. -/
theorem psi_quarter_bridge_663 {x : ℝ} (hl : 108900 ≤ x) (hu : x ≤ 439569 / 4) :
    -51.708 ≤ Chebyshev.psi x - x := by
  obtain ⟨n, hn, h⟩ :=
    clipped_bridge_bound (a := 108900) (b := 109893) (by decide) (by decide) (by decide) hl
      (hu.trans (by norm_num only))
  obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hn
  norm_num only [bridgeLower, ite_eq_right (hb.trans_lt (by decide : 109893 < 109958)).not_ge,
    ite_eq_left ha, scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- The first compressed Gaussian cell has a signed Chebyshev lower bound of
minus six. The same signed walk checks the enclosing squared-radius interval. -/
theorem psi_gaussian_first {x : ℝ} (hl : 109957 ≤ x) (hu : x ≤ 110124) :
    -6 ≤ Chebyshev.psi x - x := by
  obtain ⟨n, hn, h⟩ :=
    clipped_bridge_bound (a := 109957) (b := 110124) (by decide) (by decide) (by decide) hl hu
  norm_num only [bridgeLower, ite_eq_left (Finset.mem_Icc.mp hn).1, scale, Int.cast_neg,
    Int.cast_ofNat] at h
  linarith only [h]

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
