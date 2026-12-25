/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBinPlan
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondChirpData
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondChirpData

/-! # Frequency layout of the second transform band -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Keep only one group of column lookups live during kernel reduction.
set_option Elab.async false

/-- Row sizes covering frequencies 0 through 63. -/
private def part0 : List ℕ :=
  [0x333333242333232332222321221201000000, 0x443444344344343434343434334333340046]

/-- Check consecutive columns 0 through 182 and their frequency labels. -/
private theorem scan0 : scanPiece secondChirpData 0 0 183 64 part0 = true := by
  decide +kernel

/-- Row sizes covering frequencies 64 through 127. -/
private def part2 : List ℕ :=
  [0x4544445444444444444444444344443400b7, 0x445454455354454454454453544544530137]

/-- Check consecutive columns 183 through 447 and their frequency labels. -/
private theorem scan2 : scanPiece secondChirpData 183 64 448 128 part2 = true := by
  decide +kernel

/-- Row sizes covering frequencies 128 through 191. -/
private def part4 : List ℕ :=
  [0x6454545554545454554454554544644501c0, 0x555464555464545554644555545455440253]

/-- Check consecutive columns 448 through 745 and their frequency labels. -/
private theorem scan4 : scanPiece secondChirpData 448 128 746 192 part4 = true := by
  decide +kernel

/-- Row sizes covering frequencies 192 through 255. -/
private def part6 : List ℕ :=
  [0x5465554564555554645554645555546402ea, 0x555555555645655546555546555465550386]

/-- Check consecutive columns 746 through 1062 and their frequency labels. -/
private theorem scan6 : scanPiece secondChirpData 746 192 1063 256 part6 = true := by
  decide +kernel

/-- Row sizes covering frequencies 256 through 319. -/
private def part8 : List ℕ :=
  [0x465555565565465555655555654646550427, 0x5556564656465565564655654655556604cb]

/-- Check consecutive columns 1063 through 1394 and their frequency labels. -/
private theorem scan8 : scanPiece secondChirpData 1063 256 1395 320 part8 = true := by
  decide +kernel

/-- Row sizes covering frequencies 320 through 383. -/
private def part10 : List ℕ :=
  [0x565556564665555746556556565646560573, 0x56565656556655566556565655656556061e]

/-- Check consecutive columns 1395 through 1739 and their frequency labels. -/
private theorem scan10 : scanPiece secondChirpData 1395 320 1740 384 part10 = true := by
  decide +kernel

/-- Row sizes covering frequencies 384 through 447. -/
private def part12 : List ℕ :=
  [0x7556656565656565665565655656655606cc, 0x56656565656566565665566565665664077d]

/-- Check consecutive columns 1740 through 2093 and their frequency labels. -/
private theorem scan12 : scanPiece secondChirpData 1740 384 2094 448 part12 = true := by
  decide +kernel

/-- Row sizes covering frequencies 448 through 511. -/
private def part14 : List ℕ :=
  [0x65656656656665657556656665656656082e, 0x6657557566566665665665665665656608e3]

/-- Check consecutive columns 2094 through 2457 and their frequency labels. -/
private theorem scan14 : scanPiece secondChirpData 2094 448 2458 512 part14 = true := by
  decide +kernel

/-- Row sizes covering frequencies 512 through 575. -/
private def part16 : List ℕ :=
  [0x66656657566566665666566566575665099a, 0x656756567566665666575666566666560a52]

/-- Check consecutive columns 2458 through 2827 and their frequency labels. -/
private theorem scan16 : scanPiece secondChirpData 2458 512 2828 576 part16 = true := by
  decide +kernel

/-- Row sizes covering frequencies 576 through 639. -/
private def part18 : List ℕ :=
  [0x665765756755765756666657566657560b0c, 0x666666666575666665675666665756750bc8]

/-- Check consecutive columns 2828 through 3204 and their frequency labels. -/
private theorem scan18 : scanPiece secondChirpData 2828 576 3205 640 part18 = true := by
  decide +kernel

/-- Row sizes covering frequencies 640 through 703. -/
private def part20 : List ℕ :=
  [0x666666657666657666657656675666660c85, 0x576576666666666666756756667566660d44]

/-- Check consecutive columns 3205 through 3587 and their frequency labels. -/
private theorem scan20 : scanPiece secondChirpData 3205 640 3588 704 part20 = true := by
  decide +kernel

/-- Row sizes covering frequencies 704 through 767. -/
private def part22 : List ℕ :=
  [0x757567666666666675667575675765760e04, 0x766666666666766666666667657667560ec6]

/-- Check consecutive columns 3588 through 3976 and their frequency labels. -/
private theorem scan22 : scanPiece secondChirpData 3588 704 3977 768 part22 = true := by
  decide +kernel

/-- Row sizes covering frequencies 768 through 831. -/
private def part24 : List ℕ :=
  [0x676666675676675676666676666666750f89, 0x66766666766666766667657666667576104d]

/-- Check consecutive columns 3977 through 4369 and their frequency labels. -/
private theorem scan24 : scanPiece secondChirpData 3977 768 4370 832 part24 = true := by
  decide +kernel

/-- Row sizes covering frequencies 832 through 895. -/
private def part26 : List ℕ :=
  [0x666766666766666676676667567667571112, 0x5767666766676757666766676667666711d8]

/-- Check consecutive columns 4370 through 4767 and their frequency labels. -/
private theorem scan26 : scanPiece secondChirpData 4370 832 4768 896 part26 = true := by
  decide +kernel

/-- Row sizes covering frequencies 896 through 959. -/
private def part28 : List ℕ :=
  [0x6767576766676676675766676756766712a0, 0x666776666766676757765767667658661369]

/-- Check consecutive columns 4768 through 5169 and their frequency labels. -/
private theorem scan28 : scanPiece secondChirpData 4768 896 5170 960 part28 = true := by
  decide +kernel

/-- Row sizes covering frequencies 960 through 1023. -/
private def part30 : List ℕ :=
  [0x667667667676676676676676676757761432, 0x0000000000007576676686666775766714fd]

/-- Check consecutive columns 5170 through 5499 and their frequency labels. -/
private theorem scan30 : scanPiece secondChirpData 5170 960 5500 1024 part30 = true := by
  decide +kernel

/-- All 32 rows for the band with 5500 columns, with the remaining bins empty. -/
def secondBinPlan : BinPlan 5500 :=
  binPlan 5500 3072
    (part0 ++ part2 ++ part4 ++ part6 ++ part8 ++ part10 ++ part12 ++ part14 ++ part16 ++ part18 ++
      part20 ++
      part22 ++
      part24 ++
      part26 ++
      part28 ++
      part30)

/-- The scan checks the order and frequency of every column and the empty suffix. -/
theorem second_bin_check : secondBinPlan.check secondChirpData = true := by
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
  exact check_of_piece h15 (by decide : 1024 + 3072 = 4096)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
