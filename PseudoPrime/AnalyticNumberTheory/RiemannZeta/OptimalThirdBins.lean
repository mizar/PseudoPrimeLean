/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBinPlan
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdChirpData
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdChirpData

/-! # Frequency layout of the third transform band -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Keep only one group of column lookups live during kernel reduction.
set_option Elab.async false

/-- Row sizes covering frequencies 0 through 63. -/
private def part0 : List ℕ :=
  [0x222222222212222122112121111010000000, 0x32333232323232322232322322232223002e]

/-- Check consecutive columns 0 through 123 and their frequency labels. -/
private theorem scan0 : scanPiece thirdChirpData 0 0 124 64 part0 = true := by
  decide +kernel

/-- Row sizes covering frequencies 64 through 127. -/
private def part2 : List ℕ :=
  [0x33333333242333232432332323332332007c, 0x3334242433333333423333334233332300d5]

/-- Check consecutive columns 124 through 308 and their frequency labels. -/
private theorem scan2 : scanPiece thirdChirpData 124 64 309 128 part2 = true := by
  decide +kernel

/-- Row sizes covering frequencies 128 through 191. -/
private def part4 : List ℕ :=
  [0x334243433343334333342433333423430135, 0x43343433343434333434334333424343019b]

/-- Check consecutive columns 309 through 517 and their frequency labels. -/
private theorem scan4 : scanPiece thirdChirpData 309 128 518 192 part4 = true := by
  decide +kernel

/-- Row sizes covering frequencies 192 through 255. -/
private def part6 : List ℕ :=
  [0x434343433443424433434334433443330206, 0x443344344433353434343434344334430274]

/-- Check consecutive columns 518 through 741 and their frequency labels. -/
private theorem scan6 : scanPiece thirdChirpData 518 192 742 256 part6 = true := by
  decide +kernel

/-- Row sizes covering frequencies 256 through 319. -/
private def part8 : List ℕ :=
  [0x3434353434344344433443435334434302e6, 0x444344434353435343444344343534350359]

/-- Check consecutive columns 742 through 976 and their frequency labels. -/
private theorem scan8 : scanPiece thirdChirpData 742 256 977 320 part8 = true := by
  decide +kernel

/-- Row sizes covering frequencies 320 through 383. -/
private def part10 : List ℕ :=
  [0x5344344444344434443444344443444303d1, 0x34444354434443444443534443444434044a]

/-- Check consecutive columns 977 through 1219 and their frequency labels. -/
private theorem scan10 : scanPiece thirdChirpData 977 320 1220 384 part10 = true := by
  decide +kernel

/-- Row sizes covering frequencies 384 through 447. -/
private def part12 : List ℕ :=
  [0x4444444444444444344435434444345404c4, 0x444444354435443454435344444354430542]

/-- Check consecutive columns 1220 through 1471 and their frequency labels. -/
private theorem scan12 : scanPiece thirdChirpData 1220 384 1472 448 part12 = true := by
  decide +kernel

/-- Row sizes covering frequencies 448 through 511. -/
private def part14 : List ℕ :=
  [0x4444444444444444444444444535344405c0, 0x534445354435453445344535354345440640]

/-- Check consecutive columns 1472 through 1729 and their frequency labels. -/
private theorem scan14 : scanPiece thirdChirpData 1472 448 1730 512 part14 = true := by
  decide +kernel

/-- Row sizes covering frequencies 512 through 575. -/
private def part16 : List ℕ :=
  [0x4445435444445354444453535354444406c2, 0x544453454453544444543544445444440745]

/-- Check consecutive columns 1730 through 1993 and their frequency labels. -/
private theorem scan16 : scanPiece thirdChirpData 1730 512 1994 576 part16 = true := by
  decide +kernel

/-- Row sizes covering frequencies 576 through 639. -/
private def part18 : List ℕ :=
  [0x3535444544444535445444535444445307ca, 0x53545444535444544444544544454436084e]

/-- Check consecutive columns 1994 through 2261 and their frequency labels. -/
private theorem scan18 : scanPiece thirdChirpData 1994 576 2262 640 part18 = true := by
  decide +kernel

/-- Row sizes covering frequencies 640 through 703. -/
private def part20 : List ℕ :=
  [0x5445444455354544354535453544454408d6, 0x44454445445453545444544453545444095e]

/-- Check consecutive columns 2262 through 2533 and their frequency labels. -/
private theorem scan20 : scanPiece thirdChirpData 2262 640 2534 704 part20 = true := by
  decide +kernel

/-- Row sizes covering frequencies 704 through 767. -/
private def part22 : List ℕ :=
  [0x5453545445534545445445444545354509e6, 0x444545454445454454445454544454440a71]

/-- Check consecutive columns 2534 through 2810 and their frequency labels. -/
private theorem scan22 : scanPiece thirdChirpData 2534 704 2811 768 part22 = true := by
  decide +kernel

/-- Row sizes covering frequencies 768 through 831. -/
private def part24 : List ℕ :=
  [0x445454544455445444545445444554450afb, 0x645445444644454536444545364454450b87]

/-- Check consecutive columns 2811 through 3092 and their frequency labels. -/
private theorem scan24 : scanPiece thirdChirpData 2811 768 3093 832 part24 = true := by
  decide +kernel

/-- Row sizes covering frequencies 832 through 895. -/
private def part26 : List ℕ :=
  [0x453545454544545544545445544454530c15, 0x455355544454545544545544544545450ca1]

/-- Check consecutive columns 3093 through 3375 and their frequency labels. -/
private theorem scan26 : scanPiece thirdChirpData 3093 832 3376 896 part26 = true := by
  decide +kernel

/-- Row sizes covering frequencies 896 through 927. -/
private def part28 : List ℕ :=
  [0x000035454545454455454544545454540d30]

/-- Check consecutive columns 3376 through 3499 and their frequency labels. -/
private theorem scan28 : scanPiece thirdChirpData 3376 896 3500 928 part28 = true := by
  decide +kernel

/-- All 29 rows for the band with 3500 columns, with the remaining bins empty. -/
def thirdBinPlan : BinPlan 3500 :=
  binPlan 3500 3168
    (part0 ++ part2 ++ part4 ++ part6 ++ part8 ++ part10 ++ part12 ++ part14 ++ part16 ++ part18 ++
      part20 ++
      part22 ++
      part24 ++
      part26 ++
      part28)

/-- The scan checks the order and frequency of every column and the empty suffix. -/
theorem third_bin_check : thirdBinPlan.check thirdChirpData = true := by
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
  exact check_of_piece h14 (by decide : 928 + 3168 = 4096)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
