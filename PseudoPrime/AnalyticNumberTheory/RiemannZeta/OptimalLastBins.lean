/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBinPlan
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastChirpData
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastChirpData

/-! # Frequency layout of the last transform band -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Keep only one group of column lookups live during kernel reduction.
set_option Elab.async false

/-- Row sizes covering frequencies 0 through 63. -/
private def part0 : List ℕ :=
  [0x000010000000010000000000000000000000, 0x010000010010001000001000100000010002]

/-- Check consecutive columns 0 through 8 and their frequency labels. -/
private theorem scan0 : scanPiece lastChirpData 0 0 9 64 part0 = true := by
  decide +kernel

/-- Row sizes covering frequencies 64 through 127. -/
private def part2 : List ℕ :=
  [0x001001001001000010100010001000010009, 0x000101010000101001001000100101000012]

/-- Check consecutive columns 9 through 27 and their frequency labels. -/
private theorem scan2 : scanPiece lastChirpData 9 64 28 128 part2 = true := by
  decide +kernel

/-- Row sizes covering frequencies 128 through 191. -/
private def part4 : List ℕ :=
  [0x10100100010100110000100101001001001c, 0x101000101010100001100101001000100028]

/-- Check consecutive columns 28 through 51 and their frequency labels. -/
private theorem scan4 : scanPiece lastChirpData 28 128 52 192 part4 = true := by
  decide +kernel

/-- Row sizes covering frequencies 192 through 255. -/
private def part6 : List ℕ :=
  [0x000110010100100100110100010011000034, 0x101001010010010110010010100101010040]

/-- Check consecutive columns 52 through 77 and their frequency labels. -/
private theorem scan6 : scanPiece lastChirpData 52 192 78 256 part6 = true := by
  decide +kernel

/-- Row sizes covering frequencies 256 through 319. -/
private def part8 : List ℕ :=
  [0x01101001010101001010010101010001004e, 0x00010101010101000101101001001100005c]

/-- Check consecutive columns 78 through 104 and their frequency labels. -/
private theorem scan8 : scanPiece lastChirpData 78 256 105 320 part8 = true := by
  decide +kernel

/-- Row sizes covering frequencies 320 through 383. -/
private def part10 : List ℕ :=
  [0x101010101010001101010100101010110069, 0x020100101001100101100011010101000079]

/-- Check consecutive columns 105 through 135 and their frequency labels. -/
private theorem scan10 : scanPiece lastChirpData 105 320 136 384 part10 = true := by
  decide +kernel

/-- Row sizes covering frequencies 384 through 447. -/
private def part12 : List ℕ :=
  [0x100110010101011000101101010100100088, 0x010001110101000200101101000101100097]

/-- Check consecutive columns 136 through 165 and their frequency labels. -/
private theorem scan12 : scanPiece lastChirpData 136 384 166 448 part12 = true := by
  decide +kernel

/-- Row sizes covering frequencies 448 through 511. -/
private def part14 : List ℕ :=
  [0x1011010101001010110100101011001100a6, 0x0010110010101101001010101101100000b7]

/-- Check consecutive columns 166 through 197 and their frequency labels. -/
private theorem scan14 : scanPiece lastChirpData 166 448 198 512 part14 = true := by
  decide +kernel

/-- Row sizes covering frequencies 512 through 575. -/
private def part16 : List ℕ :=
  [0x1010002010101010100110110010101100c6, 0x1010101011010010111001100101010100d7]

/-- Check consecutive columns 198 through 231 and their frequency labels. -/
private theorem scan16 : scanPiece lastChirpData 198 512 232 576 part16 = true := by
  decide +kernel

/-- Row sizes covering frequencies 576 through 639. -/
private def part18 : List ℕ :=
  [0x1010110101001101010110010110110000e8, 0x1101001100110110100011101011001000f9]

/-- Check consecutive columns 232 through 265 and their frequency labels. -/
private theorem scan18 : scanPiece lastChirpData 232 576 266 640 part18 = true := by
  decide +kernel

/-- Row sizes covering frequencies 640 through 703. -/
private def part20 : List ℕ :=
  [0x01101001110101001110011010100110010a, 0x00102001101001101010200011011010011b]

/-- Check consecutive columns 266 through 299 and their frequency labels. -/
private theorem scan20 : scanPiece lastChirpData 266 640 300 704 part20 = true := by
  decide +kernel

/-- Row sizes covering frequencies 704 through 767. -/
private def part22 : List ℕ :=
  [0x01100201001010111001011010110101012c, 0x01110010110101100110011101010011013e]

/-- Check consecutive columns 300 through 335 and their frequency labels. -/
private theorem scan22 : scanPiece lastChirpData 300 704 336 768 part22 = true := by
  decide +kernel

/-- Row sizes covering frequencies 768 through 831. -/
private def part24 : List ℕ :=
  [0x100111001101100101101100110020010150, 0x011001110100110110101100101101100162]

/-- Check consecutive columns 336 through 371 and their frequency labels. -/
private theorem scan24 : scanPiece lastChirpData 336 768 372 832 part24 = true := by
  decide +kernel

/-- Row sizes covering frequencies 832 through 895. -/
private def part26 : List ℕ :=
  [0x111010101010110101100110110101010174, 0x001101010110110010111001110010100187]

/-- Check consecutive columns 372 through 407 and their frequency labels. -/
private theorem scan26 : scanPiece lastChirpData 372 832 408 896 part26 = true := by
  decide +kernel

/-- Row sizes covering frequencies 896 through 959. -/
private def part28 : List ℕ :=
  [0x010101110011001110011101001101110198, 0x1110101101010110110100110110110101ab]

/-- Check consecutive columns 408 through 446 and their frequency labels. -/
private theorem scan28 : scanPiece lastChirpData 408 896 447 960 part28 = true := by
  decide +kernel

/-- Row sizes covering frequencies 960 through 1023. -/
private def part30 : List ℕ :=
  [0x1011100011101101010020011101010001bf, 0x0000000101020011001101110011010101d1]

/-- Check consecutive columns 447 through 479 and their frequency labels. -/
private theorem scan30 : scanPiece lastChirpData 447 960 480 1024 part30 = true := by
  decide +kernel

/-- All 32 rows for the band with 480 columns, with the remaining bins empty. -/
def lastBinPlan : BinPlan 480 :=
  binPlan 480 3072
    (part0 ++ part2 ++ part4 ++ part6 ++ part8 ++ part10 ++ part12 ++ part14 ++ part16 ++ part18 ++
      part20 ++
      part22 ++
      part24 ++
      part26 ++
      part28 ++
      part30)

/-- The scan checks the order and frequency of every column and the empty suffix. -/
theorem last_bin_check : lastBinPlan.check lastChirpData = true := by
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
