/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBinPlan
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstChirpData
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstChirpData

/-! # Frequency layout of the first transform band -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Keep only one group of column lookups live during kernel reduction.
set_option Elab.async false

/-- Row sizes covering frequencies 0 through 63. -/
private def part0 : List ℕ :=
  [0x221222131212122021211202011100000000, 0x223132232223132222223123131312220028]

/-- Check consecutive columns 0 through 106 and their frequency labels. -/
private theorem scan0 : scanPiece firstChirpData 0 0 107 64 part0 = true := by
  decide +kernel

/-- Row sizes covering frequencies 64 through 127. -/
private def part2 : List ℕ :=
  [0x23233223232323223322322323231323006b, 0x2423323233332323233233233233232300b9]

/-- Check consecutive columns 107 through 269 and their frequency labels. -/
private theorem scan2 : scanPiece firstChirpData 107 64 270 128 part2 = true := by
  decide +kernel

/-- Row sizes covering frequencies 128 through 191. -/
private def part4 : List ℕ :=
  [0x24233333323333242323423323332333010e, 0x242423343233333334143332333333330168]

/-- Check consecutive columns 270 through 453 and their frequency labels. -/
private theorem scan4 : scanPiece firstChirpData 270 128 454 192 part4 = true := by
  decide +kernel

/-- Row sizes covering frequencies 192 through 255. -/
private def part6 : List ℕ :=
  [0x3424332433333333342334243242334301c6, 0x334334242433334243333424243333420228]

/-- Check consecutive columns 454 through 651 and their frequency labels. -/
private theorem scan6 : scanPiece firstChirpData 454 192 652 256 part6 = true := by
  decide +kernel

/-- Row sizes covering frequencies 256 through 319. -/
private def part8 : List ℕ :=
  [0x34334334243423433334342433343333028c, 0x3433433433343343433343343333343302f3]

/-- Check consecutive columns 652 through 859 and their frequency labels. -/
private theorem scan8 : scanPiece firstChirpData 652 256 860 320 part8 = true := by
  decide +kernel

/-- Row sizes covering frequencies 320 through 383. -/
private def part10 : List ℕ :=
  [0x34424334343433343433433434243433035c, 0x2533434333443343343433434334343303c7]

/-- Check consecutive columns 860 through 1074 and their frequency labels. -/
private theorem scan10 : scanPiece firstChirpData 860 320 1075 384 part10 = true := by
  decide +kernel

/-- Row sizes covering frequencies 384 through 447. -/
private def part12 : List ℕ :=
  [0x343434434244343434334334433434340433, 0x3434352443434344253343434343344304a2]

/-- Check consecutive columns 1075 through 1297 and their frequency labels. -/
private theorem scan12 : scanPiece firstChirpData 1075 384 1298 448 part12 = true := by
  decide +kernel

/-- Row sizes covering frequencies 448 through 511. -/
private def part14 : List ℕ :=
  [0x443344343443344344343434433434340512, 0x443435253344344334443434343443430584]

/-- Check consecutive columns 1298 through 1526 and their frequency labels. -/
private theorem scan14 : scanPiece firstChirpData 1298 448 1527 512 part14 = true := by
  decide +kernel

/-- Row sizes covering frequencies 512 through 575. -/
private def part16 : List ℕ :=
  [0x4343443434344353344344343434434305f7, 0x44335344353434434443434434353344066a]

/-- Check consecutive columns 1527 through 1759 and their frequency labels. -/
private theorem scan16 : scanPiece firstChirpData 1527 512 1760 576 part16 = true := by
  decide +kernel

/-- Row sizes covering frequencies 576 through 639. -/
private def part18 : List ℕ :=
  [0x3534434353443443444344344335344306e0, 0x344434435335343525434443443533440756]

/-- Check consecutive columns 1760 through 1996 and their frequency labels. -/
private theorem scan18 : scanPiece firstChirpData 1760 576 1997 640 part18 = true := by
  decide +kernel

/-- Row sizes covering frequencies 640 through 703. -/
private def part20 : List ℕ :=
  [0x3434444344344443443444434444343507cd, 0x353444344444344435343534434443450845]

/-- Check consecutive columns 1997 through 2238 and their frequency labels. -/
private theorem scan20 : scanPiece firstChirpData 1997 640 2239 704 part20 = true := by
  decide +kernel

/-- Row sizes covering frequencies 704 through 767. -/
private def part22 : List ℕ :=
  [0x3444443444444344443444344444434408bf, 0x344444344435434444344534344444440939]

/-- Check consecutive columns 2239 through 2483 and their frequency labels. -/
private theorem scan22 : scanPiece firstChirpData 2239 704 2484 768 part22 = true := by
  decide +kernel

/-- Row sizes covering frequencies 768 through 831. -/
private def part24 : List ℕ :=
  [0x4444443444354353444345344444435409b4, 0x345344444435344444434444443534530a31]

/-- Check consecutive columns 2484 through 2732 and their frequency labels. -/
private theorem scan24 : scanPiece firstChirpData 2484 768 2733 832 part24 = true := by
  decide +kernel

/-- Row sizes covering frequencies 832 through 895. -/
private def part26 : List ℕ :=
  [0x254444435345344444444443444435440aad, 0x353445345345344444444443543534450b2a]

/-- Check consecutive columns 2733 through 2984 and their frequency labels. -/
private theorem scan26 : scanPiece firstChirpData 2733 832 2985 896 part26 = true := by
  decide +kernel

/-- Row sizes covering frequencies 896 through 959. -/
private def part28 : List ℕ :=
  [0x354345434444534534444444444444440ba9, 0x354435444444435444353543544345440c28]

/-- Check consecutive columns 2985 through 3239 and their frequency labels. -/
private theorem scan28 : scanPiece firstChirpData 2985 896 3240 960 part28 = true := by
  decide +kernel

/-- Row sizes covering frequencies 960 through 1023. -/
private def part30 : List ℕ :=
  [0x544435444444444444444444444444440ca8, 0x544435444444445344453535443543530d29]

/-- Check consecutive columns 3240 through 3497 and their frequency labels. -/
private theorem scan30 : scanPiece firstChirpData 3240 960 3498 1024 part30 = true := by
  decide +kernel

/-- Row sizes covering frequencies 1024 through 1055. -/
private def part32 : List ℕ :=
  [0x000000000000000000000000000000020daa]

/-- Check consecutive columns 3498 through 3499 and their frequency labels. -/
private theorem scan32 : scanPiece firstChirpData 3498 1024 3500 1056 part32 = true := by
  decide +kernel

/-- All 33 rows for the band with 3500 columns, with the remaining bins empty. -/
def firstBinPlan : BinPlan 3500 :=
  binPlan 3500 3040
    (part0 ++ part2 ++ part4 ++ part6 ++ part8 ++ part10 ++ part12 ++ part14 ++ part16 ++ part18 ++
      part20 ++
      part22 ++
      part24 ++
      part26 ++
      part28 ++
      part30 ++
      part32)

/-- The scan checks the order and frequency of every column and the empty suffix. -/
theorem first_bin_check : firstBinPlan.check firstChirpData = true := by
  have h0 := scan0
  have h1 := scan_piece_append h0 scan2
  have h2 := scan_piece_append h1 scan4
  have h3 := scan_piece_append h2 scan6
  have h4 := scan_piece_append h3 scan8
  have h5 := scan_piece_append h4 scan10
  have h6 := scan_piece_append h5 scan12
  have h7 := scan_piece_append h6 scan14
  have h8 := scan_piece_append h7 scan16
  have h9 := scan_piece_append h8 scan18
  have h10 := scan_piece_append h9 scan20
  have h11 := scan_piece_append h10 scan22
  have h12 := scan_piece_append h11 scan24
  have h13 := scan_piece_append h12 scan26
  have h14 := scan_piece_append h13 scan28
  have h15 := scan_piece_append h14 scan30
  have h16 := scan_piece_append h15 scan32
  exact check_of_piece h16 (by decide : 1056 + 3040 = 4096)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
