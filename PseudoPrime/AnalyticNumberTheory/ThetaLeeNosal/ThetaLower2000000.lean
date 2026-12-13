/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.DirectThetaSegment
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Direct theta estimate up to 2000000 -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

private theorem cell1100000 :
    ThetaLowerSegment 1100000 1102048 (54897473521 / 50000) (11000082703 / 10000) := by
  exact
    packedTile4096 1100000 1102048 8 148 1048 _ _ (1391081 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1102048 :
    ThetaLowerSegment 1102048 1104096 (11000082703 / 10000) (22040512149 / 20000) := by
  exact
    packedTile4096 1102048 1104096 8 145 1049 _ _ (1391267 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1104096 :
    ThetaLowerSegment 1104096 1106144 (22040512149 / 20000) (110421018709 / 100000) := by
  exact
    packedTile4096 1104096 1106144 8 157 1050 _ _ (347863 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1106144 :
    ThetaLowerSegment 1106144 1108192 (110421018709 / 100000) (110629764409 / 100000) := by
  exact
    packedTile4096 1106144 1108192 8 150 1051 _ _ (695819 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1108192 :
    ThetaLowerSegment 1108192 1110240 (110629764409 / 100000) (55419964841 / 50000) := by
  exact
    packedTile4096 1108192 1110240 8 151 1052 _ _ (1391823 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1110240 :
    ThetaLowerSegment 1110240 1112288 (55419964841 / 50000) (27764966697 / 25000) := by
  exact
    packedTile4096 1110240 1112288 8 158 1053 _ _ (1392007 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1112288 :
    ThetaLowerSegment 1112288 1114336 (27764966697 / 25000) (22252903773 / 20000) := by
  exact
    packedTile4096 1112288 1114336 8 147 1054 _ _ (1392191 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1114336 :
    ThetaLowerSegment 1114336 1116384 (22252903773 / 20000) (22294118073 / 20000) := by
  exact
    packedTile4096 1114336 1116384 8 148 1055 _ _ (11139 / 800) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1116384 :
    ThetaLowerSegment 1116384 1118432 (22294118073 / 20000) (111676689097 / 100000) := by
  exact
    packedTile4096 1116384 1118432 8 148 1056 _ _ (1392559 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1118432 :
    ThetaLowerSegment 1118432 1120480 (111676689097 / 100000) (111859138299 / 100000) := by
  exact
    packedTile4096 1118432 1120480 8 131 1057 _ _ (696371 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1120480 :
    ThetaLowerSegment 1120480 1122528 (111859138299 / 100000) (112070862899 / 100000) := by
  exact
    packedTile4096 1120480 1122528 8 152 1058 _ _ (55717 / 4000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1122528 :
    ThetaLowerSegment 1122528 1124576 (112070862899 / 100000) (112265898019 / 100000) := by
  exact
    packedTile4096 1122528 1124576 8 140 1059 _ _ (348277 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1124576 :
    ThetaLowerSegment 1124576 1126624 (112265898019 / 100000) (112465138489 / 100000) := by
  exact
    packedTile4096 1124576 1126624 8 143 1060 _ _ (139329 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1126624 :
    ThetaLowerSegment 1126624 1128672 (112465138489 / 100000) (22535667941 / 20000) := by
  exact
    packedTile4096 1126624 1128672 8 153 1061 _ _ (43546 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1128672 :
    ThetaLowerSegment 1128672 1130720 (22535667941 / 20000) (22577477561 / 20000) := by
  exact
    packedTile4096 1128672 1130720 8 150 1062 _ _ (696827 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1130720 :
    ThetaLowerSegment 1130720 1132768 (22577477561 / 20000) (22619292611 / 20000) := by
  exact
    packedTile4096 1130720 1132768 8 150 1063 _ _ (278767 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1132768 :
    ThetaLowerSegment 1132768 1134816 (22619292611 / 20000) (113306959471 / 100000) := by
  exact
    packedTile4096 1132768 1134816 8 151 1064 _ _ (43563 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1134816 :
    ThetaLowerSegment 1134816 1136864 (113306959471 / 100000) (56758741609 / 50000) := by
  exact
    packedTile4096 1134816 1136864 8 151 1065 _ _ (1394197 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1136864 :
    ThetaLowerSegment 1136864 1138912 (56758741609 / 50000) (113708512867 / 100000) := by
  exact
    packedTile4096 1136864 1138912 8 137 1066 _ _ (1394377 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1138912 :
    ThetaLowerSegment 1138912 1140960 (113708512867 / 100000) (28476286351 / 25000) := by
  exact
    packedTile4096 1138912 1140960 8 141 1067 _ _ (1394557 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1140960 :
    ThetaLowerSegment 1140960 1143008 (28476286351 / 25000) (114110171743 / 100000) := by
  exact
    packedTile4096 1140960 1143008 8 147 1068 _ _ (1394737 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1143008 :
    ThetaLowerSegment 1143008 1145056 (114110171743 / 100000) (114309644731 / 100000) := by
  exact
    packedTile4096 1143008 1145056 8 143 1069 _ _ (348729 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1145056 :
    ThetaLowerSegment 1145056 1147104 (114309644731 / 100000) (114510538411 / 100000) := by
  exact
    packedTile4096 1145056 1147104 8 144 1070 _ _ (279019 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1147104 :
    ThetaLowerSegment 1147104 1149152 (114510538411 / 100000) (114704481497 / 100000) := by
  exact
    packedTile4096 1147104 1149152 8 139 1071 _ _ (697637 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1149152 :
    ThetaLowerSegment 1149152 1151200 (114704481497 / 100000) (114922172009 / 100000) := by
  exact
    packedTile4096 1149152 1151200 8 156 1071 _ _ (348863 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1151200 :
    ThetaLowerSegment 1151200 1153248 (114922172009 / 100000) (115130120879 / 100000) := by
  exact
    packedTile4096 1151200 1153248 8 149 1072 _ _ (139563 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1153248 :
    ThetaLowerSegment 1153248 1155296 (115130120879 / 100000) (115324138191 / 100000) := by
  exact
    packedTile4096 1153248 1155296 8 139 1073 _ _ (43619 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1155296 :
    ThetaLowerSegment 1155296 1157344 (115324138191 / 100000) (57773049903 / 50000) := by
  exact
    packedTile4096 1155296 1157344 8 159 1074 _ _ (279197 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1157344 :
    ThetaLowerSegment 1157344 1159392 (57773049903 / 50000) (14469265993 / 12500) := by
  exact
    packedTile4096 1157344 1159392 8 149 1075 _ _ (698081 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1159392 :
    ThetaLowerSegment 1159392 1161440 (14469265993 / 12500) (115956597099 / 100000) := by
  exact
    packedTile4096 1159392 1161440 8 145 1076 _ _ (1396339 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1161440 :
    ThetaLowerSegment 1161440 1163488 (115956597099 / 100000) (116189815271 / 100000) := by
  exact
    packedTile4096 1161440 1163488 8 167 1077 _ _ (349129 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1163488 :
    ThetaLowerSegment 1163488 1165536 (116189815271 / 100000) (116397922379 / 100000) := by
  exact
    packedTile4096 1163488 1165536 8 149 1078 _ _ (349173 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1165536 :
    ThetaLowerSegment 1165536 1167584 (116397922379 / 100000) (116594880767 / 100000) := by
  exact
    packedTile4096 1165536 1167584 8 141 1079 _ _ (349217 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1167584 :
    ThetaLowerSegment 1167584 1169632 (116594880767 / 100000) (116804437217 / 100000) := by
  exact
    packedTile4096 1167584 1169632 8 150 1080 _ _ (1397043 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1169632 :
    ThetaLowerSegment 1169632 1171680 (116804437217 / 100000) (117007033827 / 100000) := by
  exact
    packedTile4096 1169632 1171680 8 145 1081 _ _ (698609 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1171680 :
    ThetaLowerSegment 1171680 1173728 (117007033827 / 100000) (29299619167 / 25000) := by
  exact
    packedTile4096 1171680 1173728 8 137 1082 _ _ (1397393 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1173728 :
    ThetaLowerSegment 1173728 1175776 (29299619167 / 25000) (1174067143 / 1000) := by
  exact
    packedTile4096 1173728 1175776 8 149 1083 _ _ (43674 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1175776 :
    ThetaLowerSegment 1175776 1177824 (1174067143 / 1000) (58808886671 / 50000) := by
  exact
    packedTile4096 1175776 1177824 8 151 1084 _ _ (698871 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1177824 :
    ThetaLowerSegment 1177824 1179872 (58808886671 / 50000) (58917225161 / 50000) := by
  exact
    packedTile4096 1177824 1179872 8 155 1085 _ _ (349479 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1179872 :
    ThetaLowerSegment 1179872 1181920 (58917225161 / 50000) (29513487613 / 25000) := by
  exact
    packedTile4096 1179872 1181920 8 157 1086 _ _ (139809 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1181920 :
    ThetaLowerSegment 1181920 1183968 (29513487613 / 25000) (29565223381 / 25000) := by
  exact
    packedTile4096 1181920 1183968 8 148 1087 _ _ (174783 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1183968 :
    ThetaLowerSegment 1183968 1186016 (29565223381 / 25000) (59238126411 / 50000) := by
  exact
    packedTile4096 1183968 1186016 8 154 1088 _ _ (1398437 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1186016 :
    ThetaLowerSegment 1186016 1190112 (59238126411 / 50000) (29722210693 / 25000) := by
  exact
    packedTile4096 1186016 1190112 9 295 1089 _ _ (139861 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1190112 :
    ThetaLowerSegment 1190112 1194208 (29722210693 / 25000) (7456258453 / 6250) := by
  exact
    packedTile4096 1190112 1194208 9 294 1090 _ _ (699477 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1194208 :
    ThetaLowerSegment 1194208 1198304 (7456258453 / 6250) (59853665483 / 50000) := by
  exact
    packedTile4096 1194208 1198304 9 291 1092 _ _ (699649 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1198304 :
    ThetaLowerSegment 1198304 1202400 (59853665483 / 50000) (60052414363 / 50000) := by
  exact
    packedTile4096 1198304 1202400 9 284 1094 _ _ (34991 / 2500) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1202400 :
    ThetaLowerSegment 1202400 1206496 (60052414363 / 50000) (60247011861 / 50000) := by
  exact
    packedTile4096 1202400 1206496 9 278 1096 _ _ (699991 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1206496 :
    ThetaLowerSegment 1206496 1208544 (60247011861 / 50000) (12068166687 / 10000) := by
  exact
    packedTile4096 1206496 1208544 8 134 1098 _ _ (700161 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1208544 :
    ThetaLowerSegment 1208544 1210592 (12068166687 / 10000) (120881937083 / 100000) := by
  exact
    packedTile4096 1208544 1210592 8 143 1099 _ _ (1400491 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1210592 :
    ThetaLowerSegment 1210592 1212640 (120881937083 / 100000) (60546718447 / 50000) := by
  exact
    packedTile4096 1210592 1212640 8 151 1100 _ _ (1400661 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1212640 :
    ThetaLowerSegment 1212640 1214688 (60546718447 / 50000) (15165221523 / 12500) := by
  exact
    packedTile4096 1212640 1214688 8 163 1101 _ _ (140083 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1214688 :
    ThetaLowerSegment 1214688 1216736 (15165221523 / 12500) (12151370891 / 10000) := by
  exact
    packedTile4096 1214688 1216736 8 137 1102 _ _ (700499 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1216736 :
    ThetaLowerSegment 1216736 1218784 (12151370891 / 10000) (24346177959 / 20000) := by
  exact
    packedTile4096 1216736 1218784 8 155 1103 _ _ (1401167 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1218784 :
    ThetaLowerSegment 1218784 1220832 (24346177959 / 20000) (1219312807 / 1000) := by
  exact
    packedTile4096 1218784 1220832 8 143 1103 _ _ (280267 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1220832 :
    ThetaLowerSegment 1220832 1222880 (1219312807 / 1000) (122128892623 / 100000) := by
  exact
    packedTile4096 1220832 1222880 8 141 1104 _ _ (1401503 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1222880 :
    ThetaLowerSegment 1222880 1224928 (122128892623 / 100000) (122325126423 / 100000) := by
  exact
    packedTile4096 1222880 1224928 8 140 1105 _ _ (140167 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1224928 :
    ThetaLowerSegment 1224928 1226976 (122325126423 / 100000) (122542411313 / 100000) := by
  exact
    packedTile4096 1224928 1226976 8 155 1106 _ _ (700919 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1226976 :
    ThetaLowerSegment 1226976 1229024 (122542411313 / 100000) (61370047009 / 50000) := by
  exact
    packedTile4096 1226976 1229024 8 141 1107 _ _ (280401 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1229024 :
    ThetaLowerSegment 1229024 1231072 (61370047009 / 50000) (61467497963 / 50000) := by
  exact
    packedTile4096 1229024 1231072 8 139 1108 _ _ (350543 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1231072 :
    ThetaLowerSegment 1231072 1233120 (61467497963 / 50000) (30785284903 / 25000) := by
  exact
    packedTile4096 1231072 1233120 8 147 1109 _ _ (701169 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1233120 :
    ThetaLowerSegment 1233120 1235168 (30785284903 / 25000) (30831918161 / 25000) := by
  exact
    packedTile4096 1233120 1235168 8 133 1110 _ _ (175313 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1235168 :
    ThetaLowerSegment 1235168 1237216 (30831918161 / 25000) (61761321887 / 50000) := by
  exact
    packedTile4096 1235168 1237216 8 139 1111 _ _ (140267 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1237216 :
    ThetaLowerSegment 1237216 1239264 (61761321887 / 50000) (61864430333 / 50000) := by
  exact
    packedTile4096 1237216 1239264 8 147 1112 _ _ (350709 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1239264 :
    ThetaLowerSegment 1239264 1241312 (61864430333 / 50000) (123932295811 / 100000) := by
  exact
    packedTile4096 1239264 1241312 8 145 1113 _ _ (1403001 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1241312 :
    ThetaLowerSegment 1241312 1243360 (123932295811 / 100000) (24825467177 / 20000) := by
  exact
    packedTile4096 1241312 1243360 8 139 1114 _ _ (701583 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1243360 :
    ThetaLowerSegment 1243360 1245408 (24825467177 / 20000) (62169619433 / 50000) := by
  exact
    packedTile4096 1243360 1245408 8 151 1115 _ _ (1403331 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1245408 :
    ThetaLowerSegment 1245408 1247456 (62169619433 / 50000) (498221509 / 400) := by
  exact
    packedTile4096 1245408 1247456 8 154 1115 _ _ (175437 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1247456 :
    ThetaLowerSegment 1247456 1249504 (498221509 / 400) (12477575187 / 10000) := by
  exact
    packedTile4096 1247456 1249504 8 157 1116 _ _ (70183 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1249504 :
    ThetaLowerSegment 1249504 1251552 (12477575187 / 10000) (62483335967 / 50000) := by
  exact
    packedTile4096 1249504 1251552 8 136 1117 _ _ (87739 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1251552 :
    ThetaLowerSegment 1251552 1253600 (62483335967 / 50000) (12515901829 / 10000) := by
  exact
    packedTile4096 1251552 1253600 8 137 1118 _ _ (350997 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1253600 :
    ThetaLowerSegment 1253600 1255648 (12515901829 / 10000) (31345218537 / 25000) := by
  exact
    packedTile4096 1253600 1255648 8 158 1119 _ _ (1404151 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1255648 :
    ThetaLowerSegment 1255648 1257696 (31345218537 / 25000) (125587308453 / 100000) := by
  exact
    packedTile4096 1255648 1257696 8 147 1120 _ _ (280863 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1257696 :
    ThetaLowerSegment 1257696 1259744 (125587308453 / 100000) (125805002543 / 100000) := by
  exact
    packedTile4096 1257696 1259744 8 155 1121 _ _ (702239 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1259744 :
    ThetaLowerSegment 1259744 1261792 (125805002543 / 100000) (126000247503 / 100000) := by
  exact
    packedTile4096 1259744 1261792 8 139 1122 _ _ (8779 / 625) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1261792 :
    ThetaLowerSegment 1261792 1263840 (126000247503 / 100000) (2524191263 / 2000) := by
  exact
    packedTile4096 1261792 1263840 8 149 1123 _ _ (1404803 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1263840 :
    ThetaLowerSegment 1263840 1265888 (2524191263 / 2000) (3160367201 / 2500) := by
  exact
    packedTile4096 1263840 1265888 8 146 1124 _ _ (280993 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1265888 :
    ThetaLowerSegment 1265888 1267936 (3160367201 / 2500) (63315538799 / 50000) := by
  exact
    packedTile4096 1265888 1267936 8 154 1125 _ _ (1405127 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1267936 :
    ThetaLowerSegment 1267936 1269984 (63315538799 / 50000) (126834844503 / 100000) := by
  exact
    packedTile4096 1267936 1269984 8 145 1126 _ _ (1405289 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1269984 :
    ThetaLowerSegment 1269984 1272032 (126834844503 / 100000) (127049878353 / 100000) := by
  exact
    packedTile4096 1269984 1272032 8 153 1126 _ _ (28109 / 2000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1272032 :
    ThetaLowerSegment 1272032 1276128 (127049878353 / 100000) (63723833133 / 50000) := by
  exact
    packedTile4096 1272032 1276128 9 283 1127 _ _ (1405611 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1276128 :
    ThetaLowerSegment 1276128 1278176 (63723833133 / 50000) (127640279087 / 100000) := by
  exact
    packedTile4096 1276128 1278176 8 137 1129 _ _ (1405933 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1278176 :
    ThetaLowerSegment 1278176 1280224 (127640279087 / 100000) (12785259913 / 10000) := by
  exact
    packedTile4096 1278176 1280224 8 151 1130 _ _ (1406093 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1280224 :
    ThetaLowerSegment 1280224 1282272 (12785259913 / 10000) (64027549781 / 50000) := by
  exact
    packedTile4096 1280224 1282272 8 144 1131 _ _ (1406253 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1282272 :
    ThetaLowerSegment 1282272 1284320 (64027549781 / 50000) (128256216621 / 100000) := by
  exact
    packedTile4096 1282272 1284320 8 143 1132 _ _ (1406413 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1284320 :
    ThetaLowerSegment 1284320 1286368 (128256216621 / 100000) (128467202421 / 100000) := by
  exact
    packedTile4096 1284320 1286368 8 150 1133 _ _ (351643 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1286368 :
    ThetaLowerSegment 1286368 1288416 (128467202421 / 100000) (128685245881 / 100000) := by
  exact
    packedTile4096 1286368 1288416 8 155 1134 _ _ (351683 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1288416 :
    ThetaLowerSegment 1288416 1292512 (128685245881 / 100000) (129081989143 / 100000) := by
  exact
    packedTile4096 1288416 1292512 9 282 1135 _ _ (1406891 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1292512 :
    ThetaLowerSegment 1292512 1294560 (129081989143 / 100000) (129280405471 / 100000) := by
  exact
    packedTile4096 1292512 1294560 8 141 1136 _ _ (175901 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1294560 :
    ThetaLowerSegment 1294560 1296608 (129280405471 / 100000) (6474364421 / 5000) := by
  exact
    packedTile4096 1294560 1296608 8 147 1137 _ _ (1407367 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1296608 :
    ThetaLowerSegment 1296608 1298656 (6474364421 / 5000) (25937149889 / 20000) := by
  exact
    packedTile4096 1296608 1298656 8 141 1138 _ _ (56301 / 4000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1298656 :
    ThetaLowerSegment 1298656 1300704 (25937149889 / 20000) (3247246587 / 2500) := by
  exact
    packedTile4096 1298656 1300704 8 145 1139 _ _ (1407683 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1300704 :
    ThetaLowerSegment 1300704 1302752 (3247246587 / 2500) (3252385203 / 2500) := by
  exact
    packedTile4096 1300704 1302752 8 146 1140 _ _ (8799 / 625) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1302752 :
    ThetaLowerSegment 1302752 1304800 (3252385203 / 2500) (32575947919 / 25000) := by
  exact
    packedTile4096 1302752 1304800 8 148 1141 _ _ (1407997 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1304800 :
    ThetaLowerSegment 1304800 1306848 (32575947919 / 25000) (130505157841 / 100000) := by
  exact
    packedTile4096 1304800 1306848 8 143 1142 _ _ (281631 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1306848 :
    ThetaLowerSegment 1306848 1308896 (130505157841 / 100000) (32675932423 / 25000) := by
  exact
    packedTile4096 1306848 1308896 8 141 1143 _ _ (1408311 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1308896 :
    ThetaLowerSegment 1308896 1310944 (32675932423 / 25000) (32728749973 / 25000) := by
  exact
    packedTile4096 1308896 1310944 8 150 1144 _ _ (352117 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1310944 :
    ThetaLowerSegment 1310944 1312992 (32728749973 / 25000) (32781221217 / 25000) := by
  exact
    packedTile4096 1310944 1312992 8 149 1144 _ _ (88039 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1312992 :
    ThetaLowerSegment 1312992 1315040 (32781221217 / 25000) (32827710957 / 25000) := by
  exact
    packedTile4096 1312992 1315040 8 132 1145 _ _ (70439 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1315040 :
    ThetaLowerSegment 1315040 1317088 (32827710957 / 25000) (32879137121 / 25000) := by
  exact
    packedTile4096 1315040 1317088 8 146 1146 _ _ (176117 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1317088 :
    ThetaLowerSegment 1317088 1319136 (32879137121 / 25000) (4116541293 / 3125) := by
  exact
    packedTile4096 1317088 1319136 8 151 1147 _ _ (352273 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1319136 :
    ThetaLowerSegment 1319136 1321184 (4116541293 / 3125) (6595767099 / 5000) := by
  exact
    packedTile4096 1319136 1321184 8 132 1148 _ _ (1409247 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1321184 :
    ThetaLowerSegment 1321184 1323232 (6595767099 / 5000) (66078174861 / 50000) := by
  exact
    packedTile4096 1321184 1323232 8 171 1149 _ _ (704701 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1323232 :
    ThetaLowerSegment 1323232 1325280 (66078174861 / 50000) (132355097259 / 100000) := by
  exact
    packedTile4096 1323232 1325280 8 141 1150 _ _ (1409557 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1325280 :
    ThetaLowerSegment 1325280 1327328 (132355097259 / 100000) (132559505499 / 100000) := by
  exact
    packedTile4096 1325280 1327328 8 145 1151 _ _ (88107 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1327328 :
    ThetaLowerSegment 1327328 1329376 (132559505499 / 100000) (132752657141 / 100000) := by
  exact
    packedTile4096 1327328 1329376 8 137 1152 _ _ (704933 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1329376 :
    ThetaLowerSegment 1329376 1331424 (132752657141 / 100000) (132947240039 / 100000) := by
  exact
    packedTile4096 1329376 1331424 8 138 1152 _ _ (1410021 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1331424 :
    ThetaLowerSegment 1331424 1333472 (132947240039 / 100000) (133153125443 / 100000) := by
  exact
    packedTile4096 1331424 1333472 8 146 1153 _ _ (705087 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1333472 :
    ThetaLowerSegment 1333472 1335520 (133153125443 / 100000) (26669832207 / 20000) := by
  exact
    packedTile4096 1333472 1335520 8 139 1154 _ _ (176291 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1335520 :
    ThetaLowerSegment 1335520 1337568 (26669832207 / 20000) (133559322853 / 100000) := by
  exact
    packedTile4096 1335520 1337568 8 149 1155 _ _ (705241 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1337568 :
    ThetaLowerSegment 1337568 1339616 (133559322853 / 100000) (133765275563 / 100000) := by
  exact
    packedTile4096 1337568 1339616 8 146 1156 _ _ (282127 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1339616 :
    ThetaLowerSegment 1339616 1341664 (133765275563 / 100000) (133978304551 / 100000) := by
  exact
    packedTile4096 1339616 1341664 8 151 1157 _ _ (352697 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1341664 :
    ThetaLowerSegment 1341664 1343712 (133978304551 / 100000) (134192767583 / 100000) := by
  exact
    packedTile4096 1341664 1343712 8 152 1158 _ _ (1410941 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1343712 :
    ThetaLowerSegment 1343712 1345760 (134192767583 / 100000) (134390320603 / 100000) := by
  exact
    packedTile4096 1343712 1345760 8 140 1159 _ _ (1411093 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1345760 :
    ThetaLowerSegment 1345760 1347808 (134390320603 / 100000) (134587894903 / 100000) := by
  exact
    packedTile4096 1345760 1347808 8 140 1160 _ _ (282249 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1347808 :
    ThetaLowerSegment 1347808 1349856 (134587894903 / 100000) (26953993049 / 20000) := by
  exact
    packedTile4096 1347808 1349856 8 129 1160 _ _ (705699 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1349856 :
    ThetaLowerSegment 1349856 1351904 (26953993049 / 20000) (134984520693 / 100000) := by
  exact
    packedTile4096 1349856 1351904 8 152 1161 _ _ (1411549 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1351904 :
    ThetaLowerSegment 1351904 1353952 (134984520693 / 100000) (67591785267 / 50000) := by
  exact
    packedTile4096 1351904 1353952 8 141 1162 _ _ (1411701 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1353952 :
    ThetaLowerSegment 1353952 1356000 (67591785267 / 50000) (67700497871 / 50000) := by
  exact
    packedTile4096 1353952 1356000 8 154 1163 _ _ (352963 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1356000 :
    ThetaLowerSegment 1356000 1358048 (67700497871 / 50000) (2711860563 / 2000) := by
  exact
    packedTile4096 1356000 1358048 8 136 1164 _ _ (1412003 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1358048 :
    ThetaLowerSegment 1358048 1360096 (2711860563 / 2000) (33950153697 / 25000) := by
  exact
    packedTile4096 1358048 1360096 8 147 1165 _ _ (706077 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1360096 :
    ThetaLowerSegment 1360096 1362144 (33950153697 / 25000) (68003405659 / 50000) := by
  exact
    packedTile4096 1360096 1362144 8 146 1166 _ _ (282461 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1362144 :
    ThetaLowerSegment 1362144 1364192 (68003405659 / 50000) (68108633631 / 50000) := by
  exact
    packedTile4096 1362144 1364192 8 149 1167 _ _ (176557 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1364192 :
    ThetaLowerSegment 1364192 1366240 (68108633631 / 50000) (8525498067 / 6250) := by
  exact
    packedTile4096 1364192 1366240 8 135 1167 _ _ (706303 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1366240 :
    ThetaLowerSegment 1366240 1368288 (8525498067 / 6250) (17078191687 / 12500) := by
  exact
    packedTile4096 1366240 1368288 8 154 1168 _ _ (353189 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1368288 :
    ThetaLowerSegment 1368288 1370336 (17078191687 / 12500) (68415202433 / 50000) := by
  exact
    packedTile4096 1368288 1370336 8 145 1169 _ _ (706453 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1370336 :
    ThetaLowerSegment 1370336 1372384 (68415202433 / 50000) (68514116283 / 50000) := by
  exact
    packedTile4096 1370336 1372384 8 140 1170 _ _ (282611 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1372384 :
    ThetaLowerSegment 1372384 1374432 (68514116283 / 50000) (68613040563 / 50000) := by
  exact
    packedTile4096 1372384 1374432 8 140 1171 _ _ (353301 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1374432 :
    ThetaLowerSegment 1374432 1376480 (68613040563 / 50000) (6871974879 / 5000) := by
  exact
    packedTile4096 1374432 1376480 8 151 1172 _ _ (706677 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1376480 :
    ThetaLowerSegment 1376480 1378528 (6871974879 / 5000) (137655763539 / 100000) := by
  exact
    packedTile4096 1376480 1378528 8 153 1173 _ _ (1413503 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1378528 :
    ThetaLowerSegment 1378528 1380576 (137655763539 / 100000) (137870638491 / 100000) := by
  exact
    packedTile4096 1378528 1380576 8 152 1174 _ _ (1413651 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1380576 :
    ThetaLowerSegment 1380576 1382624 (137870638491 / 100000) (138078467091 / 100000) := by
  exact
    packedTile4096 1380576 1382624 8 147 1174 _ _ (7069 / 500) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1382624 :
    ThetaLowerSegment 1382624 1384672 (138078467091 / 100000) (138255210591 / 100000) := by
  exact
    packedTile4096 1382624 1384672 8 125 1175 _ _ (353487 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1384672 :
    ThetaLowerSegment 1384672 1386720 (138255210591 / 100000) (138477223663 / 100000) := by
  exact
    packedTile4096 1384672 1386720 8 157 1176 _ _ (88381 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1386720 :
    ThetaLowerSegment 1386720 1388768 (138477223663 / 100000) (138678046311 / 100000) := by
  exact
    packedTile4096 1386720 1388768 8 142 1177 _ _ (353561 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1388768 :
    ThetaLowerSegment 1388768 1390816 (138678046311 / 100000) (138884547397 / 100000) := by
  exact
    packedTile4096 1388768 1390816 8 146 1178 _ _ (1414391 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1390816 :
    ThetaLowerSegment 1390816 1392864 (138884547397 / 100000) (139074095623 / 100000) := by
  exact
    packedTile4096 1390816 1392864 8 134 1179 _ _ (1414539 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1392864 :
    ThetaLowerSegment 1392864 1394912 (139074095623 / 100000) (139286298523 / 100000) := by
  exact
    packedTile4096 1392864 1394912 8 150 1180 _ _ (707343 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1394912 :
    ThetaLowerSegment 1394912 1396960 (139286298523 / 100000) (69752798819 / 50000) := by
  exact
    packedTile4096 1394912 1396960 8 155 1181 _ _ (1414833 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1396960 :
    ThetaLowerSegment 1396960 1399008 (69752798819 / 50000) (139730579299 / 100000) := by
  exact
    packedTile4096 1396960 1399008 8 159 1181 _ _ (1414979 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1399008 :
    ThetaLowerSegment 1399008 1403104 (139730579299 / 100000) (140129644831 / 100000) := by
  exact
    packedTile4096 1399008 1403104 9 282 1182 _ _ (707563 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1403104 :
    ThetaLowerSegment 1403104 1407200 (140129644831 / 100000) (140527377289 / 100000) := by
  exact
    packedTile4096 1403104 1407200 9 281 1184 _ _ (707709 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1407200 :
    ThetaLowerSegment 1407200 1409248 (140527377289 / 100000) (140735486659 / 100000) := by
  exact
    packedTile4096 1407200 1409248 8 147 1186 _ _ (141571 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1409248 :
    ThetaLowerSegment 1409248 1411296 (140735486659 / 100000) (140942201489 / 100000) := by
  exact
    packedTile4096 1409248 1411296 8 146 1187 _ _ (283171 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1411296 :
    ThetaLowerSegment 1411296 1413344 (140942201489 / 100000) (141160265489 / 100000) := by
  exact
    packedTile4096 1411296 1413344 8 154 1187 _ _ (354 / 25) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1413344 :
    ThetaLowerSegment 1413344 1417440 (141160265489 / 100000) (141528463189 / 100000) := by
  exact
    packedTile4096 1413344 1417440 9 260 1188 _ _ (283229 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1417440 :
    ThetaLowerSegment 1417440 1419488 (141528463189 / 100000) (141721098349 / 100000) := by
  exact
    packedTile4096 1417440 1419488 8 136 1190 _ _ (283287 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1419488 :
    ThetaLowerSegment 1419488 1421536 (141721098349 / 100000) (4435203197 / 3125) := by
  exact
    packedTile4096 1419488 1421536 8 145 1191 _ _ (1416579 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1421536 :
    ThetaLowerSegment 1421536 1423584 (4435203197 / 3125) (71066671931 / 50000) := by
  exact
    packedTile4096 1421536 1423584 8 146 1192 _ _ (1416723 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1423584 :
    ThetaLowerSegment 1423584 1425632 (71066671931 / 50000) (35585051611 / 25000) := by
  exact
    packedTile4096 1423584 1425632 8 146 1193 _ _ (1416867 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1425632 :
    ThetaLowerSegment 1425632 1427680 (35585051611 / 25000) (142559843149 / 100000) := by
  exact
    packedTile4096 1425632 1427680 8 155 1193 _ _ (1417011 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1427680 :
    ThetaLowerSegment 1427680 1429728 (142559843149 / 100000) (71378413847 / 50000) := by
  exact
    packedTile4096 1427680 1429728 8 139 1194 _ _ (283431 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1429728 :
    ThetaLowerSegment 1429728 1431776 (71378413847 / 50000) (14297225699 / 10000) := by
  exact
    packedTile4096 1429728 1431776 8 152 1195 _ _ (708649 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1431776 :
    ThetaLowerSegment 1431776 1433824 (14297225699 / 10000) (143186290581 / 100000) := by
  exact
    packedTile4096 1431776 1433824 8 151 1196 _ _ (1417441 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1433824 :
    ThetaLowerSegment 1433824 1435872 (143186290581 / 100000) (143401763349 / 100000) := by
  exact
    packedTile4096 1433824 1435872 8 152 1197 _ _ (88599 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1435872 :
    ThetaLowerSegment 1435872 1439968 (143401763349 / 100000) (143812904179 / 100000) := by
  exact
    packedTile4096 1435872 1439968 9 290 1198 _ _ (1417727 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1439968 :
    ThetaLowerSegment 1439968 1444064 (143812904179 / 100000) (144211365551 / 100000) := by
  exact
    packedTile4096 1439968 1444064 9 281 1199 _ _ (354503 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1444064 :
    ThetaLowerSegment 1444064 1446112 (144211365551 / 100000) (144425528247 / 100000) := by
  exact
    packedTile4096 1444064 1446112 8 151 1201 _ _ (177287 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1446112 :
    ThetaLowerSegment 1446112 1450208 (144425528247 / 100000) (144831201229 / 100000) := by
  exact
    packedTile4096 1446112 1450208 9 286 1202 _ _ (1418437 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1450208 :
    ThetaLowerSegment 1450208 1454304 (144831201229 / 100000) (145238373869 / 100000) := by
  exact
    packedTile4096 1450208 1454304 9 287 1204 _ _ (8867 / 625) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1454304 :
    ThetaLowerSegment 1454304 1458400 (145238373869 / 100000) (145658398461 / 100000) := by
  exact
    packedTile4096 1454304 1458400 9 296 1205 _ _ (709501 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1458400 :
    ThetaLowerSegment 1458400 1462496 (145658398461 / 100000) (146075667957 / 100000) := by
  exact
    packedTile4096 1458400 1462496 9 294 1207 _ _ (354821 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1462496 :
    ThetaLowerSegment 1462496 1466592 (146075667957 / 100000) (146491600209 / 100000) := by
  exact
    packedTile4096 1462496 1466592 9 293 1209 _ _ (354891 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1466592 :
    ThetaLowerSegment 1466592 1470688 (146491600209 / 100000) (146879217621 / 100000) := by
  exact
    packedTile4096 1466592 1470688 9 273 1211 _ _ (354961 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1470688 :
    ThetaLowerSegment 1470688 1474784 (146879217621 / 100000) (147291053291 / 100000) := by
  exact
    packedTile4096 1470688 1474784 9 290 1212 _ _ (1420123 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1474784 :
    ThetaLowerSegment 1474784 1478880 (147291053291 / 100000) (73849354189 / 50000) := by
  exact
    packedTile4096 1474784 1478880 9 287 1214 _ _ (1420401 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1478880 :
    ThetaLowerSegment 1478880 1482976 (73849354189 / 50000) (9257540609 / 6250) := by
  exact
    packedTile4096 1478880 1482976 9 297 1216 _ _ (710339 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1482976 :
    ThetaLowerSegment 1482976 1487072 (9257540609 / 6250) (148525621919 / 100000) := by
  exact
    packedTile4096 1482976 1487072 9 285 1217 _ _ (284191 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1487072 :
    ThetaLowerSegment 1487072 1491168 (148525621919 / 100000) (148946305999 / 100000) := by
  exact
    packedTile4096 1487072 1491168 9 296 1219 _ _ (142123 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1491168 :
    ThetaLowerSegment 1491168 1495264 (148946305999 / 100000) (5974682871 / 4000) := by
  exact
    packedTile4096 1491168 1495264 9 296 1221 _ _ (710753 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1495264 :
    ThetaLowerSegment 1495264 1499360 (5974682871 / 4000) (29953602747 / 20000) := by
  exact
    packedTile4096 1495264 1499360 9 282 1222 _ _ (71089 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1499360 :
    ThetaLowerSegment 1499360 1503456 (29953602747 / 20000) (37544746763 / 25000) := by
  exact
    packedTile4096 1499360 1503456 9 289 1224 _ _ (1422053 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1503456 :
    ThetaLowerSegment 1503456 1507552 (37544746763 / 25000) (37652843539 / 25000) := by
  exact
    packedTile4096 1503456 1507552 9 304 1226 _ _ (711163 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1507552 :
    ThetaLowerSegment 1507552 1511648 (37652843539 / 25000) (9439351123 / 6250) := by
  exact
    packedTile4096 1507552 1511648 9 294 1227 _ _ (711299 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1511648 :
    ThetaLowerSegment 1511648 1515744 (9439351123 / 6250) (37857716827 / 25000) := by
  exact
    packedTile4096 1511648 1515744 9 282 1229 _ _ (142287 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1515744 :
    ThetaLowerSegment 1515744 1519840 (37857716827 / 25000) (37960894477 / 25000) := by
  exact
    packedTile4096 1515744 1519840 9 290 1231 _ _ (71157 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1519840 :
    ThetaLowerSegment 1519840 1523936 (37960894477 / 25000) (19029199031 / 12500) := by
  exact
    packedTile4096 1519840 1523936 9 274 1232 _ _ (142341 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1523936 :
    ThetaLowerSegment 1523936 1528032 (19029199031 / 12500) (76323229579 / 50000) := by
  exact
    packedTile4096 1523936 1528032 9 290 1234 _ _ (1423679 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1528032 :
    ThetaLowerSegment 1528032 1532128 (76323229579 / 50000) (76517598481 / 50000) := by
  exact
    packedTile4096 1528032 1532128 9 273 1236 _ _ (355987 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1532128 :
    ThetaLowerSegment 1532128 1536224 (76517598481 / 50000) (153443946667 / 100000) := by
  exact
    packedTile4096 1532128 1536224 9 287 1237 _ _ (284843 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1536224 :
    ThetaLowerSegment 1536224 1540320 (153443946667 / 100000) (153852773001 / 100000) := by
  exact
    packedTile4096 1536224 1540320 9 287 1239 _ _ (712241 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1540320 :
    ThetaLowerSegment 1540320 1544416 (153852773001 / 100000) (154240304729 / 100000) := by
  exact
    packedTile4096 1540320 1544416 9 272 1241 _ _ (1424749 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1544416 :
    ThetaLowerSegment 1544416 1548512 (154240304729 / 100000) (154660683859 / 100000) := by
  exact
    packedTile4096 1544416 1548512 9 295 1242 _ _ (712507 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1548512 :
    ThetaLowerSegment 1548512 1552608 (154660683859 / 100000) (38767434733 / 25000) := by
  exact
    packedTile4096 1548512 1552608 9 287 1244 _ _ (1425279 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1552608 :
    ThetaLowerSegment 1552608 1556704 (38767434733 / 25000) (155487423031 / 100000) := by
  exact
    packedTile4096 1552608 1556704 9 293 1246 _ _ (1425543 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1556704 :
    ThetaLowerSegment 1556704 1560800 (155487423031 / 100000) (77952592241 / 50000) := by
  exact
    packedTile4096 1556704 1560800 9 293 1247 _ _ (1425807 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1560800 :
    ThetaLowerSegment 1560800 1564896 (77952592241 / 50000) (156294501319 / 100000) := by
  exact
    packedTile4096 1560800 1564896 9 273 1249 _ _ (1426069 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1564896 :
    ThetaLowerSegment 1564896 1568992 (156294501319 / 100000) (4896817281 / 3125) := by
  exact
    packedTile4096 1564896 1568992 9 283 1250 _ _ (1426331 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1568992 :
    ThetaLowerSegment 1568992 1573088 (4896817281 / 3125) (157121851113 / 100000) := by
  exact
    packedTile4096 1568992 1573088 9 297 1252 _ _ (1426593 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1573088 :
    ThetaLowerSegment 1573088 1577184 (157121851113 / 100000) (31505130159 / 20000) := by
  exact
    packedTile4096 1573088 1577184 9 283 1254 _ _ (713427 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1577184 :
    ThetaLowerSegment 1577184 1581280 (31505130159 / 20000) (157929524057 / 100000) := by
  exact
    packedTile4096 1577184 1581280 9 283 1255 _ _ (713557 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1581280 :
    ThetaLowerSegment 1581280 1585376 (157929524057 / 100000) (31664695801 / 20000) := by
  exact
    packedTile4096 1581280 1585376 9 276 1257 _ _ (1427373 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1585376 :
    ThetaLowerSegment 1585376 1589472 (31664695801 / 20000) (1269842833 / 800) := by
  exact
    packedTile4096 1585376 1589472 9 285 1259 _ _ (89227 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1589472 :
    ThetaLowerSegment 1589472 1593568 (1269842833 / 800) (31824319197 / 20000) := by
  exact
    packedTile4096 1589472 1593568 9 274 1260 _ _ (142789 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1593568 :
    ThetaLowerSegment 1593568 1595616 (31824319197 / 20000) (4979199684 / 3125) := by
  exact
    packedTile4096 1593568 1595616 8 149 1262 _ _ (1428147 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1595616 :
    ThetaLowerSegment 1595616 1597664 (4979199684 / 3125) (19941436497 / 12500) := by
  exact
    packedTile4096 1595616 1597664 8 138 1263 _ _ (357069 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1597664 :
    ThetaLowerSegment 1597664 1599712 (19941436497 / 12500) (7986644847 / 5000) := by
  exact
    packedTile4096 1597664 1599712 8 141 1263 _ _ (357101 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1599712 :
    ThetaLowerSegment 1599712 1601760 (7986644847 / 5000) (7997358837 / 5000) := by
  exact
    packedTile4096 1599712 1601760 8 150 1264 _ _ (357133 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1601760 :
    ThetaLowerSegment 1601760 1603808 (7997358837 / 5000) (4004286909 / 2500) := by
  exact
    packedTile4096 1601760 1603808 8 157 1265 _ _ (71433 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1603808 :
    ThetaLowerSegment 1603808 1607904 (4004286909 / 2500) (40146813417 / 25000) := by
  exact
    packedTile4096 1603808 1607904 9 291 1266 _ _ (357197 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1607904 :
    ThetaLowerSegment 1607904 1612000 (40146813417 / 25000) (160988814751 / 100000) := by
  exact
    packedTile4096 1607904 1612000 9 281 1268 _ _ (1429043 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1612000 :
    ThetaLowerSegment 1612000 1616096 (160988814751 / 100000) (161383300723 / 100000) := by
  exact
    packedTile4096 1612000 1616096 9 276 1269 _ _ (1429297 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1616096 :
    ThetaLowerSegment 1616096 1618144 (161383300723 / 100000) (161583437863 / 100000) := by
  exact
    packedTile4096 1616096 1618144 8 140 1271 _ _ (1429551 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1618144 :
    ThetaLowerSegment 1618144 1620192 (161583437863 / 100000) (161787881817 / 100000) := by
  exact
    packedTile4096 1618144 1620192 8 143 1272 _ _ (714839 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1620192 :
    ThetaLowerSegment 1620192 1622240 (161787881817 / 100000) (161996633201 / 100000) := by
  exact
    packedTile4096 1620192 1622240 8 146 1272 _ _ (357451 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1622240 :
    ThetaLowerSegment 1622240 1624288 (161996633201 / 100000) (162199683261 / 100000) := by
  exact
    packedTile4096 1622240 1624288 8 142 1273 _ _ (142993 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1624288 :
    ThetaLowerSegment 1624288 1626336 (162199683261 / 100000) (40603905467 / 25000) := by
  exact
    packedTile4096 1624288 1626336 8 151 1274 _ _ (1430057 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1626336 :
    ThetaLowerSegment 1626336 1630432 (40603905467 / 25000) (16283609567 / 10000) := by
  exact
    packedTile4096 1626336 1630432 9 294 1275 _ _ (1430183 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1630432 :
    ThetaLowerSegment 1630432 1634528 (16283609567 / 10000) (81629752067 / 50000) := by
  exact
    packedTile4096 1630432 1634528 9 296 1276 _ _ (715217 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1634528 :
    ThetaLowerSegment 1634528 1638624 (81629752067 / 50000) (81824325227 / 50000) := by
  exact
    packedTile4096 1634528 1638624 9 272 1278 _ _ (286137 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1638624 :
    ThetaLowerSegment 1638624 1642720 (81824325227 / 50000) (164039295709 / 100000) := by
  exact
    packedTile4096 1638624 1642720 9 273 1280 _ _ (286187 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1642720 :
    ThetaLowerSegment 1642720 1644768 (164039295709 / 100000) (164251111089 / 100000) := by
  exact
    packedTile4096 1642720 1644768 8 148 1281 _ _ (286237 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1644768 :
    ThetaLowerSegment 1644768 1648864 (164251111089 / 100000) (1646504463 / 1000) := by
  exact
    packedTile4096 1644768 1648864 9 279 1282 _ _ (1431309 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1648864 :
    ThetaLowerSegment 1648864 1650912 (1646504463 / 1000) (82433305779 / 50000) := by
  exact
    packedTile4096 1648864 1650912 8 151 1284 _ _ (715779 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1650912 :
    ThetaLowerSegment 1650912 1655008 (82433305779 / 50000) (82639467987 / 50000) := by
  exact
    packedTile4096 1650912 1655008 9 288 1284 _ _ (715841 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1655008 :
    ThetaLowerSegment 1655008 1659104 (82639467987 / 50000) (41422474971 / 25000) := by
  exact
    packedTile4096 1655008 1659104 9 287 1286 _ _ (143193 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1659104 :
    ThetaLowerSegment 1659104 1663200 (41422474971 / 25000) (83046886899 / 50000) := by
  exact
    packedTile4096 1659104 1663200 9 282 1288 _ _ (1432177 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1663200 :
    ThetaLowerSegment 1663200 1667296 (83046886899 / 50000) (83248858683 / 50000) := by
  exact
    packedTile4096 1663200 1667296 9 282 1289 _ _ (179053 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1667296 :
    ThetaLowerSegment 1667296 1671392 (83248858683 / 50000) (20866477047 / 12500) := by
  exact
    packedTile4096 1667296 1671392 9 303 1291 _ _ (143267 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1671392 :
    ThetaLowerSegment 1671392 1675488 (20866477047 / 12500) (167340197151 / 100000) := by
  exact
    packedTile4096 1671392 1675488 9 285 1292 _ _ (286583 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1675488 :
    ThetaLowerSegment 1675488 1679584 (167340197151 / 100000) (167761546191 / 100000) := by
  exact
    packedTile4096 1675488 1679584 9 294 1294 _ _ (35829 / 2500) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1679584 :
    ThetaLowerSegment 1679584 1683680 (167761546191 / 100000) (168160032503 / 100000) := by
  exact
    packedTile4096 1679584 1683680 9 278 1295 _ _ (358351 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1683680 :
    ThetaLowerSegment 1683680 1687776 (168160032503 / 100000) (168562887591 / 100000) := by
  exact
    packedTile4096 1683680 1687776 9 281 1297 _ _ (89603 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1687776 :
    ThetaLowerSegment 1687776 1691872 (168562887591 / 100000) (168967244853 / 100000) := by
  exact
    packedTile4096 1687776 1691872 9 282 1299 _ _ (1433891 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1691872 :
    ThetaLowerSegment 1691872 1695968 (168967244853 / 100000) (42343276123 / 25000) := by
  exact
    packedTile4096 1691872 1695968 9 283 1300 _ _ (1434133 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1695968 :
    ThetaLowerSegment 1695968 1700064 (42343276123 / 25000) (84900274121 / 50000) := by
  exact
    packedTile4096 1695968 1700064 9 298 1302 _ _ (459 / 32) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1700064 :
    ThetaLowerSegment 1700064 1704160 (84900274121 / 50000) (85102554977 / 50000) := by
  exact
    packedTile4096 1700064 1704160 9 282 1303 _ _ (179327 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1704160 :
    ThetaLowerSegment 1704160 1708256 (85102554977 / 50000) (10663467441 / 6250) := by
  exact
    packedTile4096 1704160 1708256 9 286 1305 _ _ (1434857 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1708256 :
    ThetaLowerSegment 1708256 1712352 (10663467441 / 6250) (85512958399 / 50000) := by
  exact
    packedTile4096 1708256 1712352 9 286 1307 _ _ (1435097 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1712352 :
    ThetaLowerSegment 1712352 1716448 (85512958399 / 50000) (85716058443 / 50000) := by
  exact
    packedTile4096 1712352 1716448 9 283 1308 _ _ (179417 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1716448 :
    ThetaLowerSegment 1716448 1720544 (85716058443 / 50000) (85917038943 / 50000) := by
  exact
    packedTile4096 1716448 1720544 9 280 1310 _ _ (57423 / 4000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1720544 :
    ThetaLowerSegment 1720544 1724640 (85917038943 / 50000) (86112309647 / 50000) := by
  exact
    packedTile4096 1720544 1724640 9 272 1311 _ _ (717907 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1724640 :
    ThetaLowerSegment 1724640 1728736 (86112309647 / 50000) (172636765931 / 100000) := by
  exact
    packedTile4096 1724640 1728736 9 287 1313 _ _ (1436051 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1728736 :
    ThetaLowerSegment 1728736 1732832 (172636765931 / 100000) (86518745281 / 50000) := by
  exact
    packedTile4096 1728736 1732832 9 279 1314 _ _ (1436289 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1732832 :
    ThetaLowerSegment 1732832 1736928 (86518745281 / 50000) (173441154087 / 100000) := by
  exact
    packedTile4096 1732832 1736928 9 281 1316 _ _ (57461 / 4000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1736928 :
    ThetaLowerSegment 1736928 1738976 (173441154087 / 100000) (17364661091 / 10000) := by
  exact
    packedTile4096 1736928 1738976 8 143 1317 _ _ (1436761 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1738976 :
    ThetaLowerSegment 1738976 1741024 (17364661091 / 10000) (4346553569 / 2500) := by
  exact
    packedTile4096 1738976 1741024 8 150 1318 _ _ (1436879 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1741024 :
    ThetaLowerSegment 1741024 1745120 (4346553569 / 2500) (174251568947 / 100000) := by
  exact
    packedTile4096 1741024 1745120 9 271 1319 _ _ (1436997 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1745120 :
    ThetaLowerSegment 1745120 1747168 (174251568947 / 100000) (174474339907 / 100000) := by
  exact
    packedTile4096 1745120 1747168 8 155 1321 _ _ (89827 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1747168 :
    ThetaLowerSegment 1747168 1751264 (174474339907 / 100000) (174902669909 / 100000) := by
  exact
    packedTile4096 1747168 1751264 9 298 1321 _ _ (1437349 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1751264 :
    ThetaLowerSegment 1751264 1755360 (174902669909 / 100000) (175316693813 / 100000) := by
  exact
    packedTile4096 1751264 1755360 9 288 1323 _ _ (1437583 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1755360 :
    ThetaLowerSegment 1755360 1759456 (175316693813 / 100000) (87854608927 / 50000) := by
  exact
    packedTile4096 1755360 1759456 9 273 1324 _ _ (1437817 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1759456 :
    ThetaLowerSegment 1759456 1763552 (87854608927 / 50000) (22010568613 / 12500) := by
  exact
    packedTile4096 1759456 1763552 9 261 1326 _ _ (28761 / 2000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1763552 :
    ThetaLowerSegment 1763552 1765600 (22010568613 / 12500) (44071477131 / 25000) := by
  exact
    packedTile4096 1763552 1765600 8 140 1327 _ _ (1438283 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1765600 :
    ThetaLowerSegment 1765600 1767648 (44071477131 / 25000) (176497353177 / 100000) := by
  exact
    packedTile4096 1765600 1767648 8 147 1328 _ _ (1438399 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1767648 :
    ThetaLowerSegment 1767648 1769696 (176497353177 / 100000) (88351530411 / 50000) := by
  exact
    packedTile4096 1767648 1769696 8 143 1329 _ _ (287703 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1769696 :
    ThetaLowerSegment 1769696 1771744 (88351530411 / 50000) (44226476913 / 25000) := by
  exact
    packedTile4096 1769696 1771744 8 141 1330 _ _ (143863 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1771744 :
    ThetaLowerSegment 1771744 1773792 (44226476913 / 25000) (11069388099 / 6250) := by
  exact
    packedTile4096 1771744 1773792 8 142 1331 _ _ (719373 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1773792 :
    ThetaLowerSegment 1773792 1775840 (11069388099 / 6250) (88660861149 / 50000) := by
  exact
    packedTile4096 1773792 1775840 8 147 1331 _ _ (719431 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1775840 :
    ThetaLowerSegment 1775840 1777888 (88660861149 / 50000) (17751742317 / 10000) := by
  exact
    packedTile4096 1775840 1777888 8 136 1332 _ _ (1438977 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1777888 :
    ThetaLowerSegment 1777888 1779936 (17751742317 / 10000) (88868082577 / 50000) := by
  exact
    packedTile4096 1777888 1779936 8 152 1333 _ _ (359773 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1779936 :
    ThetaLowerSegment 1779936 1781984 (88868082577 / 50000) (177950606997 / 100000) := by
  exact
    packedTile4096 1779936 1781984 8 149 1334 _ _ (1439207 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1781984 :
    ThetaLowerSegment 1781984 1786080 (177950606997 / 100000) (178349299191 / 100000) := by
  exact
    packedTile4096 1781984 1786080 9 277 1334 _ _ (719661 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1786080 :
    ThetaLowerSegment 1786080 1788128 (178349299191 / 100000) (178558034231 / 100000) := by
  exact
    packedTile4096 1786080 1788128 8 145 1336 _ _ (44986 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1788128 :
    ThetaLowerSegment 1788128 1792224 (178558034231 / 100000) (286347039 / 160) := by
  exact
    packedTile4096 1788128 1792224 9 284 1337 _ _ (719833 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1792224 :
    ThetaLowerSegment 1792224 1796320 (286347039 / 160) (35877469743 / 20000) := by
  exact
    packedTile4096 1792224 1796320 9 292 1338 _ _ (287979 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1796320 :
    ThetaLowerSegment 1796320 1800416 (35877469743 / 20000) (179802104427 / 100000) := by
  exact
    packedTile4096 1796320 1800416 9 288 1340 _ _ (360031 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1800416 :
    ThetaLowerSegment 1800416 1804512 (179802104427 / 100000) (180196760601 / 100000) := by
  exact
    packedTile4096 1800416 1804512 9 274 1341 _ _ (1440351 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1804512 :
    ThetaLowerSegment 1804512 1808608 (180196760601 / 100000) (180620290827 / 100000) := by
  exact
    packedTile4096 1804512 1808608 9 294 1343 _ _ (1440579 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1808608 :
    ThetaLowerSegment 1808608 1812704 (180620290827 / 100000) (181038124277 / 100000) := by
  exact
    packedTile4096 1808608 1812704 9 290 1344 _ _ (288161 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1812704 :
    ThetaLowerSegment 1812704 1816800 (181038124277 / 100000) (181443054269 / 100000) := by
  exact
    packedTile4096 1812704 1816800 9 281 1346 _ _ (180129 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1816800 :
    ThetaLowerSegment 1816800 1820896 (181443054269 / 100000) (181840841201 / 100000) := by
  exact
    packedTile4096 1816800 1820896 9 276 1347 _ _ (1441257 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1820896 :
    ThetaLowerSegment 1820896 1824992 (181840841201 / 100000) (182264636909 / 100000) := by
  exact
    packedTile4096 1820896 1824992 9 294 1349 _ _ (720741 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1824992 :
    ThetaLowerSegment 1824992 1829088 (182264636909 / 100000) (182682731939 / 100000) := by
  exact
    packedTile4096 1824992 1829088 9 290 1350 _ _ (1441707 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1829088 :
    ThetaLowerSegment 1829088 1833184 (182682731939 / 100000) (91552608861 / 50000) := by
  exact
    packedTile4096 1829088 1833184 9 293 1352 _ _ (1441931 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1833184 :
    ThetaLowerSegment 1833184 1837280 (91552608861 / 50000) (183490273107 / 100000) := by
  exact
    packedTile4096 1833184 1837280 9 267 1353 _ _ (288431 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1837280 :
    ThetaLowerSegment 1837280 1841376 (183490273107 / 100000) (183878272789 / 100000) := by
  exact
    packedTile4096 1837280 1841376 9 269 1355 _ _ (721189 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1841376 :
    ThetaLowerSegment 1841376 1845472 (183878272789 / 100000) (46075960021 / 25000) := by
  exact
    packedTile4096 1841376 1845472 9 295 1356 _ _ (1442601 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1845472 :
    ThetaLowerSegment 1845472 1849568 (46075960021 / 25000) (184720815931 / 100000) := by
  exact
    packedTile4096 1845472 1849568 9 289 1358 _ _ (1442823 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1849568 :
    ThetaLowerSegment 1849568 1853664 (184720815931 / 100000) (185124868531 / 100000) := by
  exact
    packedTile4096 1849568 1853664 9 280 1359 _ _ (288609 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1853664 :
    ThetaLowerSegment 1853664 1857760 (185124868531 / 100000) (185553518533 / 100000) := by
  exact
    packedTile4096 1853664 1857760 9 297 1361 _ _ (721633 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1857760 :
    ThetaLowerSegment 1857760 1861856 (185553518533 / 100000) (37193271163 / 20000) := by
  exact
    packedTile4096 1857760 1861856 9 286 1362 _ _ (1443487 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1861856 :
    ThetaLowerSegment 1861856 1865952 (37193271163 / 20000) (186390805673 / 100000) := by
  exact
    packedTile4096 1861856 1865952 9 294 1364 _ _ (1443707 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1865952 :
    ThetaLowerSegment 1865952 1870048 (186390805673 / 100000) (186797993087 / 100000) := by
  exact
    packedTile4096 1865952 1870048 9 282 1365 _ _ (1443927 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1870048 :
    ThetaLowerSegment 1870048 1874144 (186797993087 / 100000) (187202353967 / 100000) := by
  exact
    packedTile4096 1870048 1874144 9 280 1367 _ _ (722073 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1874144 :
    ThetaLowerSegment 1874144 1878240 (187202353967 / 100000) (187621219817 / 100000) := by
  exact
    packedTile4096 1874144 1878240 9 290 1368 _ _ (288873 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1878240 :
    ThetaLowerSegment 1878240 1882336 (187621219817 / 100000) (188040148887 / 100000) := by
  exact
    packedTile4096 1878240 1882336 9 290 1370 _ _ (1444583 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1882336 :
    ThetaLowerSegment 1882336 1886432 (188040148887 / 100000) (188438913963 / 100000) := by
  exact
    packedTile4096 1882336 1886432 9 276 1371 _ _ (1444801 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1886432 :
    ThetaLowerSegment 1886432 1890528 (188438913963 / 100000) (188857969183 / 100000) := by
  exact
    packedTile4096 1886432 1890528 9 290 1373 _ _ (722509 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1890528 :
    ThetaLowerSegment 1890528 1894624 (188857969183 / 100000) (94634930579 / 50000) := by
  exact
    packedTile4096 1890528 1894624 9 285 1374 _ _ (289047 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1894624 :
    ThetaLowerSegment 1894624 1898720 (94634930579 / 50000) (94839462037 / 50000) := by
  exact
    packedTile4096 1894624 1898720 9 283 1376 _ _ (361363 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1898720 :
    ThetaLowerSegment 1898720 1902816 (94839462037 / 50000) (19006491743 / 10000) := by
  exact
    packedTile4096 1898720 1902816 9 267 1377 _ _ (361417 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1902816 :
    ThetaLowerSegment 1902816 1906912 (19006491743 / 10000) (19046976467 / 10000) := by
  exact
    packedTile4096 1902816 1906912 9 280 1379 _ _ (1445883 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1906912 :
    ThetaLowerSegment 1906912 1911008 (19046976467 / 10000) (95446012643 / 50000) := by
  exact
    packedTile4096 1906912 1911008 9 292 1380 _ _ (723049 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1911008 :
    ThetaLowerSegment 1911008 1915104 (95446012643 / 50000) (191312902369 / 100000) := by
  exact
    packedTile4096 1911008 1915104 9 291 1382 _ _ (1446313 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1915104 :
    ThetaLowerSegment 1915104 1919200 (191312902369 / 100000) (191726609091 / 100000) := by
  exact
    packedTile4096 1915104 1919200 9 286 1383 _ _ (1446527 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1919200 :
    ThetaLowerSegment 1919200 1923296 (191726609091 / 100000) (192131696291 / 100000) := by
  exact
    packedTile4096 1919200 1923296 9 280 1385 _ _ (72337 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1923296 :
    ThetaLowerSegment 1923296 1927392 (192131696291 / 100000) (38510551981 / 20000) := by
  exact
    packedTile4096 1923296 1927392 9 291 1386 _ _ (723477 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1927392 :
    ThetaLowerSegment 1927392 1931488 (38510551981 / 20000) (192970990879 / 100000) := by
  exact
    packedTile4096 1927392 1931488 9 289 1388 _ _ (723583 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1931488 :
    ThetaLowerSegment 1931488 1935584 (192970990879 / 100000) (7734702909 / 4000) := by
  exact
    packedTile4096 1931488 1935584 9 274 1389 _ _ (1447379 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1935584 :
    ThetaLowerSegment 1935584 1939680 (7734702909 / 4000) (38756606211 / 20000) := by
  exact
    packedTile4096 1935584 1939680 9 287 1391 _ _ (144759 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1939680 :
    ThetaLowerSegment 1939680 1943776 (38756606211 / 20000) (194201445833 / 100000) := by
  exact
    packedTile4096 1939680 1943776 9 289 1392 _ _ (723901 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1943776 :
    ThetaLowerSegment 1943776 1947872 (194201445833 / 100000) (12163926101 / 6250) := by
  exact
    packedTile4096 1943776 1947872 9 291 1394 _ _ (1448013 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1947872 :
    ThetaLowerSegment 1947872 1951968 (12163926101 / 6250) (97506918913 / 50000) := by
  exact
    packedTile4096 1947872 1951968 9 270 1395 _ _ (1448223 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1951968 :
    ThetaLowerSegment 1951968 1956064 (97506918913 / 50000) (97718390131 / 50000) := by
  exact
    packedTile4096 1951968 1956064 9 292 1397 _ _ (1448433 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1956064 :
    ThetaLowerSegment 1956064 1960160 (97718390131 / 50000) (195826465229 / 100000) := by
  exact
    packedTile4096 1956064 1960160 9 269 1398 _ _ (1448643 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1960160 :
    ThetaLowerSegment 1960160 1964256 (195826465229 / 100000) (196242285753 / 100000) := by
  exact
    packedTile4096 1960160 1964256 9 287 1400 _ _ (362213 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1964256 :
    ThetaLowerSegment 1964256 1968352 (196242285753 / 100000) (39327286069 / 20000) := by
  exact
    packedTile4096 1964256 1968352 9 272 1401 _ _ (1449061 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1968352 :
    ThetaLowerSegment 1968352 1972448 (39327286069 / 20000) (49254397023 / 25000) := by
  exact
    packedTile4096 1968352 1972448 9 263 1402 _ _ (1449269 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1972448 :
    ThetaLowerSegment 1972448 1976544 (49254397023 / 25000) (9870012501 / 5000) := by
  exact
    packedTile4096 1972448 1976544 9 264 1404 _ _ (1449477 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1976544 :
    ThetaLowerSegment 1976544 1980640 (9870012501 / 5000) (9891467839 / 5000) := by
  exact
    packedTile4096 1976544 1980640 9 296 1405 _ _ (289937 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1980640 :
    ThetaLowerSegment 1980640 1984736 (9891467839 / 5000) (9912491273 / 5000) := by
  exact
    packedTile4096 1980640 1984736 9 290 1407 _ _ (362473 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1984736 :
    ThetaLowerSegment 1984736 1988832 (9912491273 / 5000) (24832344137 / 12500) := by
  exact
    packedTile4096 1984736 1988832 9 282 1408 _ _ (725049 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1988832 :
    ThetaLowerSegment 1988832 1992928 (24832344137 / 12500) (24883467353 / 12500) := by
  exact
    packedTile4096 1988832 1992928 9 282 1410 _ _ (45322 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1992928 :
    ThetaLowerSegment 1992928 1997024 (24883467353 / 12500) (24935685713 / 12500) := by
  exact
    packedTile4096 1992928 1997024 9 288 1411 _ _ (145051 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1997024 :
    ThetaLowerSegment 1997024 1999072 (24935685713 / 12500) (199707445099 / 100000) := by
  exact
    packedTile4096 1997024 1999072 8 153 1413 _ _ (290143 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1999072 :
    ThetaLowerSegment 1999072 1999584 (199707445099 / 100000) (199755322093 / 100000) := by
  exact
    packedTile4096 1999072 1999584 6 33 1413 _ _ (725409 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1999584 :
    ThetaLowerSegment 1999584 1999840 (199755322093 / 100000) (24972498303 / 12500) := by
  exact
    packedTile4096 1999584 1999840 5 17 1414 _ _ (1450843 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1999840 :
    ThetaLowerSegment 1999840 1999968 (24972498303 / 12500) (12486883901 / 6250) := by
  exact
    packedTile4096 1999840 1999968 4 7 1414 _ _ (181357 / 12500) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell1999968 :
    ThetaLowerSegment 1999968 2000000 (12486883901 / 6250) (39958899001 / 20000) := by
  exact
    packedTile4096 1999968 2000000 2 3 1414 _ _ (1450863 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

/-- Join adjacent theta certificates from 1100000 to 1116384 at their common bounds. -/
private theorem segment_1100000_1116384 :
    ThetaLowerSegment 1100000 1116384 (54897473521 / 50000) (22294118073 / 20000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1100000 cell1102048) (segment_join cell1104096 cell1106144))
      (segment_join (segment_join cell1108192 cell1110240) (segment_join cell1112288 cell1114336)))

/-- Join adjacent theta certificates from 1116384 to 1132768 at their common bounds. -/
private theorem segment_1116384_1132768 :
    ThetaLowerSegment 1116384 1132768 (22294118073 / 20000) (22619292611 / 20000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1116384 cell1118432) (segment_join cell1120480 cell1122528))
      (segment_join (segment_join cell1124576 cell1126624) (segment_join cell1128672 cell1130720)))

/-- Join adjacent theta certificates from 1100000 to 1132768 at their common bounds. -/
private theorem segment_1100000_1132768 :
    ThetaLowerSegment 1100000 1132768 (54897473521 / 50000) (22619292611 / 20000) := by
  exact (segment_join segment_1100000_1116384 segment_1116384_1132768)

/-- Join adjacent theta certificates from 1132768 to 1149152 at their common bounds. -/
private theorem segment_1132768_1149152 :
    ThetaLowerSegment 1132768 1149152 (22619292611 / 20000) (114704481497 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1132768 cell1134816) (segment_join cell1136864 cell1138912))
      (segment_join (segment_join cell1140960 cell1143008) (segment_join cell1145056 cell1147104)))

/-- Join adjacent theta certificates from 1149152 to 1165536 at their common bounds. -/
private theorem segment_1149152_1165536 :
    ThetaLowerSegment 1149152 1165536 (114704481497 / 100000) (116397922379 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1149152 cell1151200) (segment_join cell1153248 cell1155296))
      (segment_join (segment_join cell1157344 cell1159392) (segment_join cell1161440 cell1163488)))

/-- Join adjacent theta certificates from 1132768 to 1165536 at their common bounds. -/
private theorem segment_1132768_1165536 :
    ThetaLowerSegment 1132768 1165536 (22619292611 / 20000) (116397922379 / 100000) := by
  exact (segment_join segment_1132768_1149152 segment_1149152_1165536)

/-- Join adjacent theta certificates from 1100000 to 1165536 at their common bounds. -/
private theorem segment_1100000_1165536 :
    ThetaLowerSegment 1100000 1165536 (54897473521 / 50000) (116397922379 / 100000) := by
  exact (segment_join segment_1100000_1132768 segment_1132768_1165536)

/-- Join adjacent theta certificates from 1165536 to 1181920 at their common bounds. -/
private theorem segment_1165536_1181920 :
    ThetaLowerSegment 1165536 1181920 (116397922379 / 100000) (29513487613 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1165536 cell1167584) (segment_join cell1169632 cell1171680))
      (segment_join (segment_join cell1173728 cell1175776) (segment_join cell1177824 cell1179872)))

/-- Join adjacent theta certificates from 1181920 to 1208544 at their common bounds. -/
private theorem segment_1181920_1208544 :
    ThetaLowerSegment 1181920 1208544 (29513487613 / 25000) (12068166687 / 10000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1181920 cell1183968) (segment_join cell1186016 cell1190112))
      (segment_join (segment_join cell1194208 cell1198304) (segment_join cell1202400 cell1206496)))

/-- Join adjacent theta certificates from 1165536 to 1208544 at their common bounds. -/
private theorem segment_1165536_1208544 :
    ThetaLowerSegment 1165536 1208544 (116397922379 / 100000) (12068166687 / 10000) := by
  exact (segment_join segment_1165536_1181920 segment_1181920_1208544)

/-- Join adjacent theta certificates from 1208544 to 1224928 at their common bounds. -/
private theorem segment_1208544_1224928 :
    ThetaLowerSegment 1208544 1224928 (12068166687 / 10000) (122325126423 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1208544 cell1210592) (segment_join cell1212640 cell1214688))
      (segment_join (segment_join cell1216736 cell1218784) (segment_join cell1220832 cell1222880)))

/-- Join adjacent theta certificates from 1224928 to 1241312 at their common bounds. -/
private theorem segment_1224928_1241312 :
    ThetaLowerSegment 1224928 1241312 (122325126423 / 100000) (123932295811 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1224928 cell1226976) (segment_join cell1229024 cell1231072))
      (segment_join (segment_join cell1233120 cell1235168) (segment_join cell1237216 cell1239264)))

/-- Join adjacent theta certificates from 1208544 to 1241312 at their common bounds. -/
private theorem segment_1208544_1241312 :
    ThetaLowerSegment 1208544 1241312 (12068166687 / 10000) (123932295811 / 100000) := by
  exact (segment_join segment_1208544_1224928 segment_1224928_1241312)

/-- Join adjacent theta certificates from 1165536 to 1241312 at their common bounds. -/
private theorem segment_1165536_1241312 :
    ThetaLowerSegment 1165536 1241312 (116397922379 / 100000) (123932295811 / 100000) := by
  exact (segment_join segment_1165536_1208544 segment_1208544_1241312)

/-- Join adjacent theta certificates from 1100000 to 1241312 at their common bounds. -/
private theorem segment_1100000_1241312 :
    ThetaLowerSegment 1100000 1241312 (54897473521 / 50000) (123932295811 / 100000) := by
  exact (segment_join segment_1100000_1165536 segment_1165536_1241312)

/-- Join adjacent theta certificates from 1241312 to 1257696 at their common bounds. -/
private theorem segment_1241312_1257696 :
    ThetaLowerSegment 1241312 1257696 (123932295811 / 100000) (125587308453 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1241312 cell1243360) (segment_join cell1245408 cell1247456))
      (segment_join (segment_join cell1249504 cell1251552) (segment_join cell1253600 cell1255648)))

/-- Join adjacent theta certificates from 1257696 to 1276128 at their common bounds. -/
private theorem segment_1257696_1276128 :
    ThetaLowerSegment 1257696 1276128 (125587308453 / 100000) (63723833133 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1257696 cell1259744) (segment_join cell1261792 cell1263840))
      (segment_join (segment_join cell1265888 cell1267936) (segment_join cell1269984 cell1272032)))

/-- Join adjacent theta certificates from 1241312 to 1276128 at their common bounds. -/
private theorem segment_1241312_1276128 :
    ThetaLowerSegment 1241312 1276128 (123932295811 / 100000) (63723833133 / 50000) := by
  exact (segment_join segment_1241312_1257696 segment_1257696_1276128)

/-- Join adjacent theta certificates from 1276128 to 1294560 at their common bounds. -/
private theorem segment_1276128_1294560 :
    ThetaLowerSegment 1276128 1294560 (63723833133 / 50000) (129280405471 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1276128 cell1278176) (segment_join cell1280224 cell1282272))
      (segment_join (segment_join cell1284320 cell1286368) (segment_join cell1288416 cell1292512)))

/-- Join adjacent theta certificates from 1294560 to 1310944 at their common bounds. -/
private theorem segment_1294560_1310944 :
    ThetaLowerSegment 1294560 1310944 (129280405471 / 100000) (32728749973 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1294560 cell1296608) (segment_join cell1298656 cell1300704))
      (segment_join (segment_join cell1302752 cell1304800) (segment_join cell1306848 cell1308896)))

/-- Join adjacent theta certificates from 1276128 to 1310944 at their common bounds. -/
private theorem segment_1276128_1310944 :
    ThetaLowerSegment 1276128 1310944 (63723833133 / 50000) (32728749973 / 25000) := by
  exact (segment_join segment_1276128_1294560 segment_1294560_1310944)

/-- Join adjacent theta certificates from 1241312 to 1310944 at their common bounds. -/
private theorem segment_1241312_1310944 :
    ThetaLowerSegment 1241312 1310944 (123932295811 / 100000) (32728749973 / 25000) := by
  exact (segment_join segment_1241312_1276128 segment_1276128_1310944)

/-- Join adjacent theta certificates from 1310944 to 1327328 at their common bounds. -/
private theorem segment_1310944_1327328 :
    ThetaLowerSegment 1310944 1327328 (32728749973 / 25000) (132559505499 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1310944 cell1312992) (segment_join cell1315040 cell1317088))
      (segment_join (segment_join cell1319136 cell1321184) (segment_join cell1323232 cell1325280)))

/-- Join adjacent theta certificates from 1327328 to 1343712 at their common bounds. -/
private theorem segment_1327328_1343712 :
    ThetaLowerSegment 1327328 1343712 (132559505499 / 100000) (134192767583 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1327328 cell1329376) (segment_join cell1331424 cell1333472))
      (segment_join (segment_join cell1335520 cell1337568) (segment_join cell1339616 cell1341664)))

/-- Join adjacent theta certificates from 1310944 to 1343712 at their common bounds. -/
private theorem segment_1310944_1343712 :
    ThetaLowerSegment 1310944 1343712 (32728749973 / 25000) (134192767583 / 100000) := by
  exact (segment_join segment_1310944_1327328 segment_1327328_1343712)

/-- Join adjacent theta certificates from 1343712 to 1360096 at their common bounds. -/
private theorem segment_1343712_1360096 :
    ThetaLowerSegment 1343712 1360096 (134192767583 / 100000) (33950153697 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1343712 cell1345760) (segment_join cell1347808 cell1349856))
      (segment_join (segment_join cell1351904 cell1353952) (segment_join cell1356000 cell1358048)))

/-- Join adjacent theta certificates from 1360096 to 1376480 at their common bounds. -/
private theorem segment_1360096_1376480 :
    ThetaLowerSegment 1360096 1376480 (33950153697 / 25000) (6871974879 / 5000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1360096 cell1362144) (segment_join cell1364192 cell1366240))
      (segment_join (segment_join cell1368288 cell1370336) (segment_join cell1372384 cell1374432)))

/-- Join adjacent theta certificates from 1343712 to 1376480 at their common bounds. -/
private theorem segment_1343712_1376480 :
    ThetaLowerSegment 1343712 1376480 (134192767583 / 100000) (6871974879 / 5000) := by
  exact (segment_join segment_1343712_1360096 segment_1360096_1376480)

/-- Join adjacent theta certificates from 1310944 to 1376480 at their common bounds. -/
private theorem segment_1310944_1376480 :
    ThetaLowerSegment 1310944 1376480 (32728749973 / 25000) (6871974879 / 5000) := by
  exact (segment_join segment_1310944_1343712 segment_1343712_1376480)

/-- Join adjacent theta certificates from 1241312 to 1376480 at their common bounds. -/
private theorem segment_1241312_1376480 :
    ThetaLowerSegment 1241312 1376480 (123932295811 / 100000) (6871974879 / 5000) := by
  exact (segment_join segment_1241312_1310944 segment_1310944_1376480)

/-- Join adjacent theta certificates from 1100000 to 1376480 at their common bounds. -/
private theorem segment_1100000_1376480 :
    ThetaLowerSegment 1100000 1376480 (54897473521 / 50000) (6871974879 / 5000) := by
  exact (segment_join segment_1100000_1241312 segment_1241312_1376480)

/-- Join adjacent theta certificates from 1376480 to 1392864 at their common bounds. -/
private theorem segment_1376480_1392864 :
    ThetaLowerSegment 1376480 1392864 (6871974879 / 5000) (139074095623 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1376480 cell1378528) (segment_join cell1380576 cell1382624))
      (segment_join (segment_join cell1384672 cell1386720) (segment_join cell1388768 cell1390816)))

/-- Join adjacent theta certificates from 1392864 to 1413344 at their common bounds. -/
private theorem segment_1392864_1413344 :
    ThetaLowerSegment 1392864 1413344 (139074095623 / 100000) (141160265489 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1392864 cell1394912) (segment_join cell1396960 cell1399008))
      (segment_join (segment_join cell1403104 cell1407200) (segment_join cell1409248 cell1411296)))

/-- Join adjacent theta certificates from 1376480 to 1413344 at their common bounds. -/
private theorem segment_1376480_1413344 :
    ThetaLowerSegment 1376480 1413344 (6871974879 / 5000) (141160265489 / 100000) := by
  exact (segment_join segment_1376480_1392864 segment_1392864_1413344)

/-- Join adjacent theta certificates from 1413344 to 1431776 at their common bounds. -/
private theorem segment_1413344_1431776 :
    ThetaLowerSegment 1413344 1431776 (141160265489 / 100000) (14297225699 / 10000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1413344 cell1417440) (segment_join cell1419488 cell1421536))
      (segment_join (segment_join cell1423584 cell1425632) (segment_join cell1427680 cell1429728)))

/-- Join adjacent theta certificates from 1431776 to 1458400 at their common bounds. -/
private theorem segment_1431776_1458400 :
    ThetaLowerSegment 1431776 1458400 (14297225699 / 10000) (145658398461 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1431776 cell1433824) (segment_join cell1435872 cell1439968))
      (segment_join (segment_join cell1444064 cell1446112) (segment_join cell1450208 cell1454304)))

/-- Join adjacent theta certificates from 1413344 to 1458400 at their common bounds. -/
private theorem segment_1413344_1458400 :
    ThetaLowerSegment 1413344 1458400 (141160265489 / 100000) (145658398461 / 100000) := by
  exact (segment_join segment_1413344_1431776 segment_1431776_1458400)

/-- Join adjacent theta certificates from 1376480 to 1458400 at their common bounds. -/
private theorem segment_1376480_1458400 :
    ThetaLowerSegment 1376480 1458400 (6871974879 / 5000) (145658398461 / 100000) := by
  exact (segment_join segment_1376480_1413344 segment_1413344_1458400)

/-- Join adjacent theta certificates from 1458400 to 1491168 at their common bounds. -/
private theorem segment_1458400_1491168 :
    ThetaLowerSegment 1458400 1491168 (145658398461 / 100000) (148946305999 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1458400 cell1462496) (segment_join cell1466592 cell1470688))
      (segment_join (segment_join cell1474784 cell1478880) (segment_join cell1482976 cell1487072)))

/-- Join adjacent theta certificates from 1491168 to 1523936 at their common bounds. -/
private theorem segment_1491168_1523936 :
    ThetaLowerSegment 1491168 1523936 (148946305999 / 100000) (19029199031 / 12500) := by
  exact
    (segment_join
      (segment_join (segment_join cell1491168 cell1495264) (segment_join cell1499360 cell1503456))
      (segment_join (segment_join cell1507552 cell1511648) (segment_join cell1515744 cell1519840)))

/-- Join adjacent theta certificates from 1458400 to 1523936 at their common bounds. -/
private theorem segment_1458400_1523936 :
    ThetaLowerSegment 1458400 1523936 (145658398461 / 100000) (19029199031 / 12500) := by
  exact (segment_join segment_1458400_1491168 segment_1491168_1523936)

/-- Join adjacent theta certificates from 1523936 to 1556704 at their common bounds. -/
private theorem segment_1523936_1556704 :
    ThetaLowerSegment 1523936 1556704 (19029199031 / 12500) (155487423031 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1523936 cell1528032) (segment_join cell1532128 cell1536224))
      (segment_join (segment_join cell1540320 cell1544416) (segment_join cell1548512 cell1552608)))

/-- Join adjacent theta certificates from 1556704 to 1589472 at their common bounds. -/
private theorem segment_1556704_1589472 :
    ThetaLowerSegment 1556704 1589472 (155487423031 / 100000) (1269842833 / 800) := by
  exact
    (segment_join
      (segment_join (segment_join cell1556704 cell1560800) (segment_join cell1564896 cell1568992))
      (segment_join (segment_join cell1573088 cell1577184) (segment_join cell1581280 cell1585376)))

/-- Join adjacent theta certificates from 1523936 to 1589472 at their common bounds. -/
private theorem segment_1523936_1589472 :
    ThetaLowerSegment 1523936 1589472 (19029199031 / 12500) (1269842833 / 800) := by
  exact (segment_join segment_1523936_1556704 segment_1556704_1589472)

/-- Join adjacent theta certificates from 1458400 to 1589472 at their common bounds. -/
private theorem segment_1458400_1589472 :
    ThetaLowerSegment 1458400 1589472 (145658398461 / 100000) (1269842833 / 800) := by
  exact (segment_join segment_1458400_1523936 segment_1523936_1589472)

/-- Join adjacent theta certificates from 1376480 to 1589472 at their common bounds. -/
private theorem segment_1376480_1589472 :
    ThetaLowerSegment 1376480 1589472 (6871974879 / 5000) (1269842833 / 800) := by
  exact (segment_join segment_1376480_1458400 segment_1458400_1589472)

/-- Join adjacent theta certificates from 1589472 to 1612000 at their common bounds. -/
private theorem segment_1589472_1612000 :
    ThetaLowerSegment 1589472 1612000 (1269842833 / 800) (160988814751 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1589472 cell1593568) (segment_join cell1595616 cell1597664))
      (segment_join (segment_join cell1599712 cell1601760) (segment_join cell1603808 cell1607904)))

/-- Join adjacent theta certificates from 1612000 to 1634528 at their common bounds. -/
private theorem segment_1612000_1634528 :
    ThetaLowerSegment 1612000 1634528 (160988814751 / 100000) (81629752067 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1612000 cell1616096) (segment_join cell1618144 cell1620192))
      (segment_join (segment_join cell1622240 cell1624288) (segment_join cell1626336 cell1630432)))

/-- Join adjacent theta certificates from 1589472 to 1634528 at their common bounds. -/
private theorem segment_1589472_1634528 :
    ThetaLowerSegment 1589472 1634528 (1269842833 / 800) (81629752067 / 50000) := by
  exact (segment_join segment_1589472_1612000 segment_1612000_1634528)

/-- Join adjacent theta certificates from 1634528 to 1663200 at their common bounds. -/
private theorem segment_1634528_1663200 :
    ThetaLowerSegment 1634528 1663200 (81629752067 / 50000) (83046886899 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1634528 cell1638624) (segment_join cell1642720 cell1644768))
      (segment_join (segment_join cell1648864 cell1650912) (segment_join cell1655008 cell1659104)))

/-- Join adjacent theta certificates from 1663200 to 1695968 at their common bounds. -/
private theorem segment_1663200_1695968 :
    ThetaLowerSegment 1663200 1695968 (83046886899 / 50000) (42343276123 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1663200 cell1667296) (segment_join cell1671392 cell1675488))
      (segment_join (segment_join cell1679584 cell1683680) (segment_join cell1687776 cell1691872)))

/-- Join adjacent theta certificates from 1634528 to 1695968 at their common bounds. -/
private theorem segment_1634528_1695968 :
    ThetaLowerSegment 1634528 1695968 (81629752067 / 50000) (42343276123 / 25000) := by
  exact (segment_join segment_1634528_1663200 segment_1663200_1695968)

/-- Join adjacent theta certificates from 1589472 to 1695968 at their common bounds. -/
private theorem segment_1589472_1695968 :
    ThetaLowerSegment 1589472 1695968 (1269842833 / 800) (42343276123 / 25000) := by
  exact (segment_join segment_1589472_1634528 segment_1634528_1695968)

/-- Join adjacent theta certificates from 1695968 to 1728736 at their common bounds. -/
private theorem segment_1695968_1728736 :
    ThetaLowerSegment 1695968 1728736 (42343276123 / 25000) (172636765931 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1695968 cell1700064) (segment_join cell1704160 cell1708256))
      (segment_join (segment_join cell1712352 cell1716448) (segment_join cell1720544 cell1724640)))

/-- Join adjacent theta certificates from 1728736 to 1755360 at their common bounds. -/
private theorem segment_1728736_1755360 :
    ThetaLowerSegment 1728736 1755360 (172636765931 / 100000) (175316693813 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1728736 cell1732832) (segment_join cell1736928 cell1738976))
      (segment_join (segment_join cell1741024 cell1745120) (segment_join cell1747168 cell1751264)))

/-- Join adjacent theta certificates from 1695968 to 1755360 at their common bounds. -/
private theorem segment_1695968_1755360 :
    ThetaLowerSegment 1695968 1755360 (42343276123 / 25000) (175316693813 / 100000) := by
  exact (segment_join segment_1695968_1728736 segment_1728736_1755360)

/-- Join adjacent theta certificates from 1755360 to 1775840 at their common bounds. -/
private theorem segment_1755360_1775840 :
    ThetaLowerSegment 1755360 1775840 (175316693813 / 100000) (88660861149 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1755360 cell1759456) (segment_join cell1763552 cell1765600))
      (segment_join (segment_join cell1767648 cell1769696) (segment_join cell1771744 cell1773792)))

/-- Join adjacent theta certificates from 1775840 to 1800416 at their common bounds. -/
private theorem segment_1775840_1800416 :
    ThetaLowerSegment 1775840 1800416 (88660861149 / 50000) (179802104427 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1775840 cell1777888) (segment_join cell1779936 cell1781984))
      (segment_join (segment_join cell1786080 cell1788128) (segment_join cell1792224 cell1796320)))

/-- Join adjacent theta certificates from 1755360 to 1800416 at their common bounds. -/
private theorem segment_1755360_1800416 :
    ThetaLowerSegment 1755360 1800416 (175316693813 / 100000) (179802104427 / 100000) := by
  exact (segment_join segment_1755360_1775840 segment_1775840_1800416)

/-- Join adjacent theta certificates from 1695968 to 1800416 at their common bounds. -/
private theorem segment_1695968_1800416 :
    ThetaLowerSegment 1695968 1800416 (42343276123 / 25000) (179802104427 / 100000) := by
  exact (segment_join segment_1695968_1755360 segment_1755360_1800416)

/-- Join adjacent theta certificates from 1589472 to 1800416 at their common bounds. -/
private theorem segment_1589472_1800416 :
    ThetaLowerSegment 1589472 1800416 (1269842833 / 800) (179802104427 / 100000) := by
  exact (segment_join segment_1589472_1695968 segment_1695968_1800416)

/-- Join adjacent theta certificates from 1376480 to 1800416 at their common bounds. -/
private theorem segment_1376480_1800416 :
    ThetaLowerSegment 1376480 1800416 (6871974879 / 5000) (179802104427 / 100000) := by
  exact (segment_join segment_1376480_1589472 segment_1589472_1800416)

/-- Join adjacent theta certificates from 1100000 to 1800416 at their common bounds. -/
private theorem segment_1100000_1800416 :
    ThetaLowerSegment 1100000 1800416 (54897473521 / 50000) (179802104427 / 100000) := by
  exact (segment_join segment_1100000_1376480 segment_1376480_1800416)

/-- Join adjacent theta certificates from 1800416 to 1833184 at their common bounds. -/
private theorem segment_1800416_1833184 :
    ThetaLowerSegment 1800416 1833184 (179802104427 / 100000) (91552608861 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1800416 cell1804512) (segment_join cell1808608 cell1812704))
      (segment_join (segment_join cell1816800 cell1820896) (segment_join cell1824992 cell1829088)))

/-- Join adjacent theta certificates from 1833184 to 1865952 at their common bounds. -/
private theorem segment_1833184_1865952 :
    ThetaLowerSegment 1833184 1865952 (91552608861 / 50000) (186390805673 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1833184 cell1837280) (segment_join cell1841376 cell1845472))
      (segment_join (segment_join cell1849568 cell1853664) (segment_join cell1857760 cell1861856)))

/-- Join adjacent theta certificates from 1800416 to 1865952 at their common bounds. -/
private theorem segment_1800416_1865952 :
    ThetaLowerSegment 1800416 1865952 (179802104427 / 100000) (186390805673 / 100000) := by
  exact (segment_join segment_1800416_1833184 segment_1833184_1865952)

/-- Join adjacent theta certificates from 1865952 to 1898720 at their common bounds. -/
private theorem segment_1865952_1898720 :
    ThetaLowerSegment 1865952 1898720 (186390805673 / 100000) (94839462037 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1865952 cell1870048) (segment_join cell1874144 cell1878240))
      (segment_join (segment_join cell1882336 cell1886432) (segment_join cell1890528 cell1894624)))

/-- Join adjacent theta certificates from 1898720 to 1931488 at their common bounds. -/
private theorem segment_1898720_1931488 :
    ThetaLowerSegment 1898720 1931488 (94839462037 / 50000) (192970990879 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1898720 cell1902816) (segment_join cell1906912 cell1911008))
      (segment_join (segment_join cell1915104 cell1919200) (segment_join cell1923296 cell1927392)))

/-- Join adjacent theta certificates from 1865952 to 1931488 at their common bounds. -/
private theorem segment_1865952_1931488 :
    ThetaLowerSegment 1865952 1931488 (186390805673 / 100000) (192970990879 / 100000) := by
  exact (segment_join segment_1865952_1898720 segment_1898720_1931488)

/-- Join adjacent theta certificates from 1800416 to 1931488 at their common bounds. -/
private theorem segment_1800416_1931488 :
    ThetaLowerSegment 1800416 1931488 (179802104427 / 100000) (192970990879 / 100000) := by
  exact (segment_join segment_1800416_1865952 segment_1865952_1931488)

/-- Join adjacent theta certificates from 1931488 to 1964256 at their common bounds. -/
private theorem segment_1931488_1964256 :
    ThetaLowerSegment 1931488 1964256 (192970990879 / 100000) (196242285753 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1931488 cell1935584) (segment_join cell1939680 cell1943776))
      (segment_join (segment_join cell1947872 cell1951968) (segment_join cell1956064 cell1960160)))

/-- Join adjacent theta certificates from 1964256 to 1997024 at their common bounds. -/
private theorem segment_1964256_1997024 :
    ThetaLowerSegment 1964256 1997024 (196242285753 / 100000) (24935685713 / 12500) := by
  exact
    (segment_join
      (segment_join (segment_join cell1964256 cell1968352) (segment_join cell1972448 cell1976544))
      (segment_join (segment_join cell1980640 cell1984736) (segment_join cell1988832 cell1992928)))

/-- Join adjacent theta certificates from 1931488 to 1997024 at their common bounds. -/
private theorem segment_1931488_1997024 :
    ThetaLowerSegment 1931488 1997024 (192970990879 / 100000) (24935685713 / 12500) := by
  exact (segment_join segment_1931488_1964256 segment_1964256_1997024)

/-- Join adjacent theta certificates from 1997024 to 2000000 at their common bounds. -/
private theorem segment_1997024_2000000 :
    ThetaLowerSegment 1997024 2000000 (24935685713 / 12500) (39958899001 / 20000) := by
  exact
    (segment_join
      (segment_join (segment_join cell1997024 cell1999072) (segment_join cell1999584 cell1999840))
      cell1999968)

/-- Join adjacent theta certificates from 1931488 to 2000000 at their common bounds. -/
private theorem segment_1931488_2000000 :
    ThetaLowerSegment 1931488 2000000 (192970990879 / 100000) (39958899001 / 20000) := by
  exact (segment_join segment_1931488_1997024 segment_1997024_2000000)

/-- Join adjacent theta certificates from 1800416 to 2000000 at their common bounds. -/
private theorem segment_1800416_2000000 :
    ThetaLowerSegment 1800416 2000000 (179802104427 / 100000) (39958899001 / 20000) := by
  exact (segment_join segment_1800416_1931488 segment_1931488_2000000)

/-- The verified prime counts propagate the entry bound across this closed interval. -/
theorem theta_segment_1100000_2000000 :
    ThetaLowerSegment 1100000 2000000 (54897473521 / 50000) (39958899001 / 20000) := by
  exact (segment_join segment_1100000_1800416 segment_1800416_2000000)

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
