/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBinPlan
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthChirpData
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthChirpData

/-! # Frequency layout of the fourth transform band -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Keep only one group of column lookups live during kernel reduction.
set_option Elab.async false

/-- Row sizes covering frequencies 0 through 63. -/
private def part0 : List ℕ :=
  [0x010110101010101001010001000000000000, 0x10111101111011011011101101101101000b]

/-- Check consecutive columns 0 through 33 and their frequency labels. -/
private theorem scan0 : scanPiece fourthChirpData 0 0 34 64 part0 = true := by
  decide +kernel

/-- Row sizes covering frequencies 64 through 127. -/
private def part2 : List ℕ :=
  [0x111102101111101120111110111101110022, 0x12101111111111111111111101112011003e]

/-- Check consecutive columns 34 through 92 and their frequency labels. -/
private theorem scan2 : scanPiece fourthChirpData 34 64 93 128 part2 = true := by
  decide +kernel

/-- Row sizes covering frequencies 128 through 191. -/
private def part4 : List ℕ :=
  [0x11210202110211111120111120120111005d, 0x02111111202021111112110211111120007e]

/-- Check consecutive columns 93 through 159 and their frequency labels. -/
private theorem scan4 : scanPiece fourthChirpData 93 128 160 192 part4 = true := by
  decide +kernel

/-- Row sizes covering frequencies 192 through 255. -/
private def part6 : List ℕ :=
  [0x2011211112111111211120112111111200a0, 0x2111121111211111210212110221012100c5]

/-- Check consecutive columns 160 through 234 and their frequency labels. -/
private theorem scan6 : scanPiece fourthChirpData 160 192 235 256 part6 = true := by
  decide +kernel

/-- Row sizes covering frequencies 256 through 319. -/
private def part8 : List ℕ :=
  [0x1121022111112102211111211112111100eb, 0x112111211202121111211121111211120111]

/-- Check consecutive columns 235 through 312 and their frequency labels. -/
private theorem scan8 : scanPiece fourthChirpData 235 256 313 320 part8 = true := by
  decide +kernel

/-- Row sizes covering frequencies 320 through 383. -/
private def part10 : List ℕ :=
  [0x021121112111212111211112120211210139, 0x202112111212021211113102202112120161]

/-- Check consecutive columns 313 through 394 and their frequency labels. -/
private theorem scan10 : scanPiece fourthChirpData 313 320 395 384 part10 = true := by
  decide +kernel

/-- Row sizes covering frequencies 384 through 447. -/
private def part12 : List ℕ :=
  [0x22021121113021112202121112121121018b, 0x2121112211121202121121211121211101b6]

/-- Check consecutive columns 395 through 480 and their frequency labels. -/
private theorem scan12 : scanPiece fourthChirpData 395 384 481 448 part12 = true := by
  decide +kernel

/-- Row sizes covering frequencies 448 through 511. -/
private def part14 : List ℕ :=
  [0x1212112112112211112202211211211101e1, 0x01221112211121211212112121112121020c]

/-- Check consecutive columns 481 through 566 and their frequency labels. -/
private theorem scan14 : scanPiece fourthChirpData 481 448 567 512 part14 = true := by
  decide +kernel

/-- Row sizes covering frequencies 512 through 575. -/
private def part16 : List ℕ :=
  [0x211131112122021211212111221121130237, 0x121212112121202212111302121211210265]

/-- Check consecutive columns 567 through 657 and their frequency labels. -/
private theorem scan16 : scanPiece fourthChirpData 567 512 658 576 part16 = true := by
  decide +kernel

/-- Row sizes covering frequencies 576 through 639. -/
private def part18 : List ℕ :=
  [0x212111221122121121211121212121120292, 0x2112112212112121122112121211221102c0]

/-- Check consecutive columns 658 through 749 and their frequency labels. -/
private theorem scan18 : scanPiece fourthChirpData 658 576 750 640 part18 = true := by
  decide +kernel

/-- Row sizes covering frequencies 640 through 703. -/
private def part20 : List ℕ :=
  [0x1121211221211212112211212211211202ee, 0x21211221121212122022121122112122031c]

/-- Check consecutive columns 750 through 843 and their frequency labels. -/
private theorem scan20 : scanPiece fourthChirpData 750 640 844 704 part20 = true := by
  decide +kernel

/-- Row sizes covering frequencies 704 through 767. -/
private def part22 : List ℕ :=
  [0x12112212112220221211221122112112034c, 0x31211212211212121220222120222112037b]

/-- Check consecutive columns 844 through 939 and their frequency labels. -/
private theorem scan22 : scanPiece fourthChirpData 844 704 940 768 part22 = true := by
  decide +kernel

/-- Row sizes covering frequencies 768 through 831. -/
private def part24 : List ℕ :=
  [0x1212112212121220221212121212122003ac, 0x2112212112212212112211212121221203db]

/-- Check consecutive columns 940 through 1035 and their frequency labels. -/
private theorem scan24 : scanPiece fourthChirpData 940 768 1036 832 part24 = true := by
  decide +kernel

/-- Row sizes covering frequencies 832 through 895. -/
private def part26 : List ℕ :=
  [0x21122121212211222022121212211212040c, 0x22211221122121122122122112122121043d]

/-- Check consecutive columns 1036 through 1134 and their frequency labels. -/
private theorem scan26 : scanPiece fourthChirpData 1036 832 1135 896 part26 = true := by
  decide +kernel

/-- Row sizes covering frequencies 896 through 959. -/
private def part28 : List ℕ :=
  [0x12212211311212121221212121222111046f, 0x1312121221122121212212121212122104a0]

/-- Check consecutive columns 1135 through 1233 and their frequency labels. -/
private theorem scan28 : scanPiece fourthChirpData 1135 896 1234 960 part28 = true := by
  decide +kernel

/-- Row sizes covering frequencies 960 through 1023. -/
private def part30 : List ℕ :=
  [0x2121212122121221122220222121122104d2, 0x221212211221221221122121131212120504]

/-- Check consecutive columns 1234 through 1334 and their frequency labels. -/
private theorem scan30 : scanPiece fourthChirpData 1234 960 1335 1024 part30 = true := by
  decide +kernel

/-- All 32 rows for the band with 1335 columns, with the remaining bins empty. -/
def fourthBinPlan : BinPlan 1335 :=
  binPlan 1335 3072
    (part0 ++ part2 ++ part4 ++ part6 ++ part8 ++ part10 ++ part12 ++ part14 ++ part16 ++ part18 ++
      part20 ++
      part22 ++
      part24 ++
      part26 ++
      part28 ++
      part30)

/-- The scan checks the order and frequency of every column and the empty suffix. -/
theorem fourth_bin_check : fourthBinPlan.check fourthChirpData = true := by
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
