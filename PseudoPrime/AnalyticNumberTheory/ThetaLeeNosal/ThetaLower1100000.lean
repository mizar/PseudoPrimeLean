/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.DirectThetaSegment
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Direct theta estimate up to 1100000 -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

private theorem cell1050624 :
    ThetaLowerSegment 1050624 1052672 (5243944 / 5) (656706177 / 625) := by
  exact
    packedTile4096 1050624 1052672 8 140 1024 _ _ (173311 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1052672 :
    ThetaLowerSegment 1052672 1054720 (656706177 / 625) (52637722019 / 50000) := by
  exact
    packedTile4096 1052672 1054720 8 146 1025 _ _ (1386683 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1054720 :
    ThetaLowerSegment 1054720 1056768 (52637722019 / 50000) (52737577163 / 50000) := by
  exact
    packedTile4096 1054720 1056768 8 144 1026 _ _ (1386877 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1056768 :
    ThetaLowerSegment 1056768 1058816 (52737577163 / 50000) (21136365581 / 20000) := by
  exact
    packedTile4096 1056768 1058816 8 149 1027 _ _ (1387071 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1058816 :
    ThetaLowerSegment 1058816 1060864 (21136365581 / 20000) (10587743227 / 10000) := by
  exact
    packedTile4096 1058816 1060864 8 141 1028 _ _ (277453 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1060864 :
    ThetaLowerSegment 1060864 1062912 (10587743227 / 10000) (53030288363 / 50000) := by
  exact
    packedTile4096 1060864 1062912 8 132 1029 _ _ (693729 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1062912 :
    ThetaLowerSegment 1062912 1064960 (53030288363 / 50000) (6642489099 / 6250) := by
  exact
    packedTile4096 1062912 1064960 8 158 1030 _ _ (1387651 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1064960 :
    ThetaLowerSegment 1064960 1067008 (6642489099 / 6250) (10647689929 / 10000) := by
  exact
    packedTile4096 1064960 1067008 8 142 1031 _ _ (1387843 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1067008 :
    ThetaLowerSegment 1067008 1069056 (10647689929 / 10000) (10668788061 / 10000) := by
  exact
    packedTile4096 1067008 1069056 8 152 1032 _ _ (277607 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1069056 :
    ThetaLowerSegment 1069056 1071104 (10668788061 / 10000) (106894726433 / 100000) := by
  exact
    packedTile4096 1069056 1071104 8 149 1033 _ _ (1388227 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1071104 :
    ThetaLowerSegment 1071104 1073152 (106894726433 / 100000) (26774011797 / 25000) := by
  exact
    packedTile4096 1071104 1073152 8 145 1034 _ _ (1388419 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1073152 :
    ThetaLowerSegment 1073152 1075200 (26774011797 / 25000) (26826778977 / 25000) := by
  exact
    packedTile4096 1073152 1075200 8 152 1035 _ _ (138861 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1075200 :
    ThetaLowerSegment 1075200 1077248 (26826778977 / 25000) (26878511777 / 25000) := by
  exact
    packedTile4096 1075200 1077248 8 149 1036 _ _ (1736 / 125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1077248 :
    ThetaLowerSegment 1077248 1079296 (26878511777 / 25000) (13463563231 / 12500) := by
  exact
    packedTile4096 1077248 1079296 8 140 1037 _ _ (1388991 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1079296 :
    ThetaLowerSegment 1079296 1081344 (13463563231 / 12500) (3373097179 / 3125) := by
  exact
    packedTile4096 1079296 1081344 8 166 1038 _ _ (69459 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1081344 :
    ThetaLowerSegment 1081344 1083392 (3373097179 / 3125) (3379349344 / 3125) := by
  exact
    packedTile4096 1081344 1083392 8 144 1039 _ _ (138937 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1083392 :
    ThetaLowerSegment 1083392 1085440 (3379349344 / 3125) (54168248193 / 50000) := by
  exact
    packedTile4096 1083392 1085440 8 142 1040 _ _ (1389559 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1085440 :
    ThetaLowerSegment 1085440 1087488 (54168248193 / 50000) (54266920301 / 50000) := by
  exact
    packedTile4096 1085440 1087488 8 142 1041 _ _ (347437 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1087488 :
    ThetaLowerSegment 1087488 1089536 (54266920301 / 50000) (27184192851 / 25000) := by
  exact
    packedTile4096 1087488 1089536 8 146 1042 _ _ (1389937 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1089536 :
    ThetaLowerSegment 1089536 1091584 (27184192851 / 25000) (108943900029 / 100000) := by
  exact
    packedTile4096 1089536 1091584 8 149 1043 _ _ (11121 / 800) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1091584 :
    ThetaLowerSegment 1091584 1093632 (108943900029 / 100000) (54575528333 / 50000) := by
  exact
    packedTile4096 1091584 1093632 8 149 1044 _ _ (1390313 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1093632 :
    ThetaLowerSegment 1093632 1095680 (54575528333 / 50000) (54686768333 / 50000) := by
  exact
    packedTile4096 1093632 1095680 8 160 1045 _ _ (2781 / 200) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1095680 :
    ThetaLowerSegment 1095680 1097728 (54686768333 / 50000) (13697072121 / 12500) := by
  exact
    packedTile4096 1095680 1097728 8 146 1046 _ _ (1390687 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1097728 :
    ThetaLowerSegment 1097728 1099776 (13697072121 / 12500) (27443520269 / 25000) := by
  exact
    packedTile4096 1097728 1099776 8 142 1047 _ _ (695437 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1099776 :
    ThetaLowerSegment 1099776 1099904 (27443520269 / 25000) (27446997919 / 25000) := by
  exact
    packedTile4096 1099776 1099904 4 10 1048 _ _ (69553 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1099904 :
    ThetaLowerSegment 1099904 1099968 (27446997919 / 25000) (27448388991 / 25000) := by
  exact
    packedTile4096 1099904 1099968 3 4 1048 _ _ (43471 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1099968 :
    ThetaLowerSegment 1099968 1100000 (27448388991 / 25000) (54897473521 / 50000) := by
  exact
    packedTile4096 1099968 1100000 2 1 1048 _ _ (695539 / 50000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Join adjacent theta certificates from 1050624 to 1067008 at their common bounds. -/
private theorem segment_1050624_1067008 :
    ThetaLowerSegment 1050624 1067008 (5243944 / 5) (10647689929 / 10000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1050624 cell1052672) (segment_join cell1054720 cell1056768))
      (segment_join (segment_join cell1058816 cell1060864) (segment_join cell1062912 cell1064960)))

/-- Join adjacent theta certificates from 1067008 to 1083392 at their common bounds. -/
private theorem segment_1067008_1083392 :
    ThetaLowerSegment 1067008 1083392 (10647689929 / 10000) (3379349344 / 3125) := by
  exact
    (segment_join
      (segment_join (segment_join cell1067008 cell1069056) (segment_join cell1071104 cell1073152))
      (segment_join (segment_join cell1075200 cell1077248) (segment_join cell1079296 cell1081344)))

/-- Join adjacent theta certificates from 1050624 to 1083392 at their common bounds. -/
private theorem segment_1050624_1083392 :
    ThetaLowerSegment 1050624 1083392 (5243944 / 5) (3379349344 / 3125) := by
  exact (segment_join segment_1050624_1067008 segment_1067008_1083392)

/-- Join adjacent theta certificates from 1083392 to 1099776 at their common bounds. -/
private theorem segment_1083392_1099776 :
    ThetaLowerSegment 1083392 1099776 (3379349344 / 3125) (27443520269 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1083392 cell1085440) (segment_join cell1087488 cell1089536))
      (segment_join (segment_join cell1091584 cell1093632) (segment_join cell1095680 cell1097728)))

/-- Join adjacent theta certificates from 1099776 to 1100000 at their common bounds. -/
private theorem segment_1099776_1100000 :
    ThetaLowerSegment 1099776 1100000 (27443520269 / 25000) (54897473521 / 50000) := by
  exact (segment_join (segment_join cell1099776 cell1099904) cell1099968)

/-- Join adjacent theta certificates from 1083392 to 1100000 at their common bounds. -/
private theorem segment_1083392_1100000 :
    ThetaLowerSegment 1083392 1100000 (3379349344 / 3125) (54897473521 / 50000) := by
  exact (segment_join segment_1083392_1099776 segment_1099776_1100000)

/-- The verified prime counts propagate the entry bound across this closed interval. -/
theorem theta_segment_1050624_1100000 :
    ThetaLowerSegment 1050624 1100000 (5243944 / 5) (54897473521 / 50000) := by
  exact (segment_join segment_1050624_1083392 segment_1083392_1100000)

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
