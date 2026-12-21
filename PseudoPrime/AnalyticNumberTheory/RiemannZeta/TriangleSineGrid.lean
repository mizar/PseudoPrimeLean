/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleProposals
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleBlocks00
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleBlocks01
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleBlocks02
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleBlocks03
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleBlocks04
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleBlocks05
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleBlocks06
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleBlocks07
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleBlocks08
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleBlocks09
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleBlocks10
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleBlocks11

/-! # Complete finite sine grid for the 300 proposed ordinates -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Append a single verified block to a contiguous prefix. -/
private theorem extend_batch {n : ℕ} (h : ∀ k < n, sineBatch k = true) (hn : sineBatch n = true) :
    ∀ k < n + 1, sineBatch k = true := by
  intro k hk
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with he | he
  · exact he.symm ▸ hn
  · exact h k he

/-- The 96 verified blocks cover all grid indices from 6656 through
389632, including every pair of overlapping boundary digits. -/
theorem triangle_sine_grid : TriangleSineGrid := by
  apply triangle_grid_checked
  have h0 : ∀ k < 0, sineBatch k = true := fun k hk ↦ False.elim (Nat.not_lt_zero k hk)
  have h1 := extend_batch (n := 0) h0 sine_batch_0
  have h2 := extend_batch (n := 1) h1 sine_batch_1
  have h3 := extend_batch (n := 2) h2 sine_batch_2
  have h4 := extend_batch (n := 3) h3 sine_batch_3
  have h5 := extend_batch (n := 4) h4 sine_batch_4
  have h6 := extend_batch (n := 5) h5 sine_batch_5
  have h7 := extend_batch (n := 6) h6 sine_batch_6
  have h8 := extend_batch (n := 7) h7 sine_batch_7
  have h9 := extend_batch (n := 8) h8 sine_batch_8
  have h10 := extend_batch (n := 9) h9 sine_batch_9
  have h11 := extend_batch (n := 10) h10 sine_batch_10
  have h12 := extend_batch (n := 11) h11 sine_batch_11
  have h13 := extend_batch (n := 12) h12 sine_batch_12
  have h14 := extend_batch (n := 13) h13 sine_batch_13
  have h15 := extend_batch (n := 14) h14 sine_batch_14
  have h16 := extend_batch (n := 15) h15 sine_batch_15
  have h17 := extend_batch (n := 16) h16 sine_batch_16
  have h18 := extend_batch (n := 17) h17 sine_batch_17
  have h19 := extend_batch (n := 18) h18 sine_batch_18
  have h20 := extend_batch (n := 19) h19 sine_batch_19
  have h21 := extend_batch (n := 20) h20 sine_batch_20
  have h22 := extend_batch (n := 21) h21 sine_batch_21
  have h23 := extend_batch (n := 22) h22 sine_batch_22
  have h24 := extend_batch (n := 23) h23 sine_batch_23
  have h25 := extend_batch (n := 24) h24 sine_batch_24
  have h26 := extend_batch (n := 25) h25 sine_batch_25
  have h27 := extend_batch (n := 26) h26 sine_batch_26
  have h28 := extend_batch (n := 27) h27 sine_batch_27
  have h29 := extend_batch (n := 28) h28 sine_batch_28
  have h30 := extend_batch (n := 29) h29 sine_batch_29
  have h31 := extend_batch (n := 30) h30 sine_batch_30
  have h32 := extend_batch (n := 31) h31 sine_batch_31
  have h33 := extend_batch (n := 32) h32 sine_batch_32
  have h34 := extend_batch (n := 33) h33 sine_batch_33
  have h35 := extend_batch (n := 34) h34 sine_batch_34
  have h36 := extend_batch (n := 35) h35 sine_batch_35
  have h37 := extend_batch (n := 36) h36 sine_batch_36
  have h38 := extend_batch (n := 37) h37 sine_batch_37
  have h39 := extend_batch (n := 38) h38 sine_batch_38
  have h40 := extend_batch (n := 39) h39 sine_batch_39
  have h41 := extend_batch (n := 40) h40 sine_batch_40
  have h42 := extend_batch (n := 41) h41 sine_batch_41
  have h43 := extend_batch (n := 42) h42 sine_batch_42
  have h44 := extend_batch (n := 43) h43 sine_batch_43
  have h45 := extend_batch (n := 44) h44 sine_batch_44
  have h46 := extend_batch (n := 45) h45 sine_batch_45
  have h47 := extend_batch (n := 46) h46 sine_batch_46
  have h48 := extend_batch (n := 47) h47 sine_batch_47
  have h49 := extend_batch (n := 48) h48 sine_batch_48
  have h50 := extend_batch (n := 49) h49 sine_batch_49
  have h51 := extend_batch (n := 50) h50 sine_batch_50
  have h52 := extend_batch (n := 51) h51 sine_batch_51
  have h53 := extend_batch (n := 52) h52 sine_batch_52
  have h54 := extend_batch (n := 53) h53 sine_batch_53
  have h55 := extend_batch (n := 54) h54 sine_batch_54
  have h56 := extend_batch (n := 55) h55 sine_batch_55
  have h57 := extend_batch (n := 56) h56 sine_batch_56
  have h58 := extend_batch (n := 57) h57 sine_batch_57
  have h59 := extend_batch (n := 58) h58 sine_batch_58
  have h60 := extend_batch (n := 59) h59 sine_batch_59
  have h61 := extend_batch (n := 60) h60 sine_batch_60
  have h62 := extend_batch (n := 61) h61 sine_batch_61
  have h63 := extend_batch (n := 62) h62 sine_batch_62
  have h64 := extend_batch (n := 63) h63 sine_batch_63
  have h65 := extend_batch (n := 64) h64 sine_batch_64
  have h66 := extend_batch (n := 65) h65 sine_batch_65
  have h67 := extend_batch (n := 66) h66 sine_batch_66
  have h68 := extend_batch (n := 67) h67 sine_batch_67
  have h69 := extend_batch (n := 68) h68 sine_batch_68
  have h70 := extend_batch (n := 69) h69 sine_batch_69
  have h71 := extend_batch (n := 70) h70 sine_batch_70
  have h72 := extend_batch (n := 71) h71 sine_batch_71
  have h73 := extend_batch (n := 72) h72 sine_batch_72
  have h74 := extend_batch (n := 73) h73 sine_batch_73
  have h75 := extend_batch (n := 74) h74 sine_batch_74
  have h76 := extend_batch (n := 75) h75 sine_batch_75
  have h77 := extend_batch (n := 76) h76 sine_batch_76
  have h78 := extend_batch (n := 77) h77 sine_batch_77
  have h79 := extend_batch (n := 78) h78 sine_batch_78
  have h80 := extend_batch (n := 79) h79 sine_batch_79
  have h81 := extend_batch (n := 80) h80 sine_batch_80
  have h82 := extend_batch (n := 81) h81 sine_batch_81
  have h83 := extend_batch (n := 82) h82 sine_batch_82
  have h84 := extend_batch (n := 83) h83 sine_batch_83
  have h85 := extend_batch (n := 84) h84 sine_batch_84
  have h86 := extend_batch (n := 85) h85 sine_batch_85
  have h87 := extend_batch (n := 86) h86 sine_batch_86
  have h88 := extend_batch (n := 87) h87 sine_batch_87
  have h89 := extend_batch (n := 88) h88 sine_batch_88
  have h90 := extend_batch (n := 89) h89 sine_batch_89
  have h91 := extend_batch (n := 90) h90 sine_batch_90
  have h92 := extend_batch (n := 91) h91 sine_batch_91
  have h93 := extend_batch (n := 92) h92 sine_batch_92
  have h94 := extend_batch (n := 93) h93 sine_batch_93
  have h95 := extend_batch (n := 94) h94 sine_batch_94
  have h96 := extend_batch (n := 95) h95 sine_batch_95
  exact h96

/-- Only the endpoint checks remain after the certified sine grid.
Under RH they imply the improved minimum for the entire half-line. -/
theorem psi_6649_of_signs (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x)
    (hz : ∀ i, triangleCheck (triangleCenter i) = true) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.649 (Real.log x)) := by
  exact psi_6649_of_checks hRH hx hz triangle_sine_grid

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
