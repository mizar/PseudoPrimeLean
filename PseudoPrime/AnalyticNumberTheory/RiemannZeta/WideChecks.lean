/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideUpper
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideOverlap

import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks00
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks01
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks02
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks03
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks04
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks05
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks06
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks07
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks08
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks09
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks10
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks11
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks12
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks13
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks14
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks15
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks16
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks17
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks18
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks19
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks20
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks21
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks22
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks23
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks24
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks25
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks26
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks27
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks28
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks29
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks30
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks31
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks32
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks33
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks34
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks35
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks36
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks37
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks38
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks39
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks40
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks41
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks42
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks43
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks44
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks45
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks46
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks47
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks48
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks49
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks50
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks51
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks52
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks53
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks54
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks55
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks56
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks57
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks58
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks59
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks60
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks61
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks62
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks63
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks64
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks65
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks66
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks67
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBlocks68

/-! # Certified blocks for both log ranges -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Append a verified block to the already certified prefix. -/
private theorem extend_wide {n : ℕ} (h : ∀ k < n, wideBatch k = true) (hn : wideBatch n = true) :
    ∀ k < n + 1, wideBatch k = true := by
  intro k hk
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with he | he
  · exact he.symm ▸ hn
  · exact h k he

/-- The first 100 blocks bound the initial part of the sine grid. -/
private theorem first_wide : ∀ k < 100, wideBatch k = true := by
  have h0 : ∀ k < 0, wideBatch k = true := fun k hk ↦ False.elim (Nat.not_lt_zero k hk)
  have h1 := extend_wide (n := 0) h0 wide_batch_0
  have h2 := extend_wide (n := 1) h1 wide_batch_1
  have h3 := extend_wide (n := 2) h2 wide_batch_2
  have h4 := extend_wide (n := 3) h3 wide_batch_3
  have h5 := extend_wide (n := 4) h4 wide_batch_4
  have h6 := extend_wide (n := 5) h5 wide_batch_5
  have h7 := extend_wide (n := 6) h6 wide_batch_6
  have h8 := extend_wide (n := 7) h7 wide_batch_7
  have h9 := extend_wide (n := 8) h8 wide_batch_8
  have h10 := extend_wide (n := 9) h9 wide_batch_9
  have h11 := extend_wide (n := 10) h10 wide_batch_10
  have h12 := extend_wide (n := 11) h11 wide_batch_11
  have h13 := extend_wide (n := 12) h12 wide_batch_12
  have h14 := extend_wide (n := 13) h13 wide_batch_13
  have h15 := extend_wide (n := 14) h14 wide_batch_14
  have h16 := extend_wide (n := 15) h15 wide_batch_15
  have h17 := extend_wide (n := 16) h16 wide_batch_16
  have h18 := extend_wide (n := 17) h17 wide_batch_17
  have h19 := extend_wide (n := 18) h18 wide_batch_18
  have h20 := extend_wide (n := 19) h19 wide_batch_19
  have h21 := extend_wide (n := 20) h20 wide_batch_20
  have h22 := extend_wide (n := 21) h21 wide_batch_21
  have h23 := extend_wide (n := 22) h22 wide_batch_22
  have h24 := extend_wide (n := 23) h23 wide_batch_23
  have h25 := extend_wide (n := 24) h24 wide_batch_24
  have h26 := extend_wide (n := 25) h25 wide_batch_25
  have h27 := extend_wide (n := 26) h26 wide_batch_26
  have h28 := extend_wide (n := 27) h27 wide_batch_27
  have h29 := extend_wide (n := 28) h28 wide_batch_28
  have h30 := extend_wide (n := 29) h29 wide_batch_29
  have h31 := extend_wide (n := 30) h30 wide_batch_30
  have h32 := extend_wide (n := 31) h31 wide_batch_31
  have h33 := extend_wide (n := 32) h32 wide_batch_32
  have h34 := extend_wide (n := 33) h33 wide_batch_33
  have h35 := extend_wide (n := 34) h34 wide_batch_34
  have h36 := extend_wide (n := 35) h35 wide_batch_35
  have h37 := extend_wide (n := 36) h36 wide_batch_36
  have h38 := extend_wide (n := 37) h37 wide_batch_37
  have h39 := extend_wide (n := 38) h38 wide_batch_38
  have h40 := extend_wide (n := 39) h39 wide_batch_39
  have h41 := extend_wide (n := 40) h40 wide_batch_40
  have h42 := extend_wide (n := 41) h41 wide_batch_41
  have h43 := extend_wide (n := 42) h42 wide_batch_42
  have h44 := extend_wide (n := 43) h43 wide_batch_43
  have h45 := extend_wide (n := 44) h44 wide_batch_44
  have h46 := extend_wide (n := 45) h45 wide_batch_45
  have h47 := extend_wide (n := 46) h46 wide_batch_46
  have h48 := extend_wide (n := 47) h47 wide_batch_47
  have h49 := extend_wide (n := 48) h48 wide_batch_48
  have h50 := extend_wide (n := 49) h49 wide_batch_49
  have h51 := extend_wide (n := 50) h50 wide_batch_50
  have h52 := extend_wide (n := 51) h51 wide_batch_51
  have h53 := extend_wide (n := 52) h52 wide_batch_52
  have h54 := extend_wide (n := 53) h53 wide_batch_53
  have h55 := extend_wide (n := 54) h54 wide_batch_54
  have h56 := extend_wide (n := 55) h55 wide_batch_55
  have h57 := extend_wide (n := 56) h56 wide_batch_56
  have h58 := extend_wide (n := 57) h57 wide_batch_57
  have h59 := extend_wide (n := 58) h58 wide_batch_58
  have h60 := extend_wide (n := 59) h59 wide_batch_59
  have h61 := extend_wide (n := 60) h60 wide_batch_60
  have h62 := extend_wide (n := 61) h61 wide_batch_61
  have h63 := extend_wide (n := 62) h62 wide_batch_62
  have h64 := extend_wide (n := 63) h63 wide_batch_63
  have h65 := extend_wide (n := 64) h64 wide_batch_64
  have h66 := extend_wide (n := 65) h65 wide_batch_65
  have h67 := extend_wide (n := 66) h66 wide_batch_66
  have h68 := extend_wide (n := 67) h67 wide_batch_67
  have h69 := extend_wide (n := 68) h68 wide_batch_68
  have h70 := extend_wide (n := 69) h69 wide_batch_69
  have h71 := extend_wide (n := 70) h70 wide_batch_70
  have h72 := extend_wide (n := 71) h71 wide_batch_71
  have h73 := extend_wide (n := 72) h72 wide_batch_72
  have h74 := extend_wide (n := 73) h73 wide_batch_73
  have h75 := extend_wide (n := 74) h74 wide_batch_74
  have h76 := extend_wide (n := 75) h75 wide_batch_75
  have h77 := extend_wide (n := 76) h76 wide_batch_76
  have h78 := extend_wide (n := 77) h77 wide_batch_77
  have h79 := extend_wide (n := 78) h78 wide_batch_78
  have h80 := extend_wide (n := 79) h79 wide_batch_79
  have h81 := extend_wide (n := 80) h80 wide_batch_80
  have h82 := extend_wide (n := 81) h81 wide_batch_81
  have h83 := extend_wide (n := 82) h82 wide_batch_82
  have h84 := extend_wide (n := 83) h83 wide_batch_83
  have h85 := extend_wide (n := 84) h84 wide_batch_84
  have h86 := extend_wide (n := 85) h85 wide_batch_85
  have h87 := extend_wide (n := 86) h86 wide_batch_86
  have h88 := extend_wide (n := 87) h87 wide_batch_87
  have h89 := extend_wide (n := 88) h88 wide_batch_88
  have h90 := extend_wide (n := 89) h89 wide_batch_89
  have h91 := extend_wide (n := 90) h90 wide_batch_90
  have h92 := extend_wide (n := 91) h91 wide_batch_91
  have h93 := extend_wide (n := 92) h92 wide_batch_92
  have h94 := extend_wide (n := 93) h93 wide_batch_93
  have h95 := extend_wide (n := 94) h94 wide_batch_94
  have h96 := extend_wide (n := 95) h95 wide_batch_95
  have h97 := extend_wide (n := 96) h96 wide_batch_96
  have h98 := extend_wide (n := 97) h97 wide_batch_97
  have h99 := extend_wide (n := 98) h98 wide_batch_98
  have h100 := extend_wide (n := 99) h99 wide_batch_99
  exact h100

/-- The 135 dense blocks cover the full prefix through 781. -/
theorem prefix_batches : ∀ k < 135, wideBatch k = true := by
  have h100 := first_wide
  have h101 := extend_wide (n := 100) h100 wide_batch_100
  have h102 := extend_wide (n := 101) h101 wide_batch_101
  have h103 := extend_wide (n := 102) h102 wide_batch_102
  have h104 := extend_wide (n := 103) h103 wide_batch_103
  have h105 := extend_wide (n := 104) h104 wide_batch_104
  have h106 := extend_wide (n := 105) h105 wide_batch_105
  have h107 := extend_wide (n := 106) h106 wide_batch_106
  have h108 := extend_wide (n := 107) h107 wide_batch_107
  have h109 := extend_wide (n := 108) h108 wide_batch_108
  have h110 := extend_wide (n := 109) h109 wide_batch_109
  have h111 := extend_wide (n := 110) h110 wide_batch_110
  have h112 := extend_wide (n := 111) h111 wide_batch_111
  have h113 := extend_wide (n := 112) h112 wide_batch_112
  have h114 := extend_wide (n := 113) h113 wide_batch_113
  have h115 := extend_wide (n := 114) h114 wide_batch_114
  have h116 := extend_wide (n := 115) h115 wide_batch_115
  have h117 := extend_wide (n := 116) h116 wide_batch_116
  have h118 := extend_wide (n := 117) h117 wide_batch_117
  have h119 := extend_wide (n := 118) h118 wide_batch_118
  have h120 := extend_wide (n := 119) h119 wide_batch_119
  have h121 := extend_wide (n := 120) h120 wide_batch_120
  have h122 := extend_wide (n := 121) h121 wide_batch_121
  have h123 := extend_wide (n := 122) h122 wide_batch_122
  have h124 := extend_wide (n := 123) h123 wide_batch_123
  have h125 := extend_wide (n := 124) h124 wide_batch_124
  have h126 := extend_wide (n := 125) h125 wide_batch_125
  have h127 := extend_wide (n := 126) h126 wide_batch_126
  have h128 := extend_wide (n := 127) h127 wide_batch_127
  have h129 := extend_wide (n := 128) h128 wide_batch_128
  have h130 := extend_wide (n := 129) h129 wide_batch_129
  have h131 := extend_wide (n := 130) h130 wide_batch_130
  have h132 := extend_wide (n := 131) h131 wide_batch_131
  have h133 := extend_wide (n := 132) h132 wide_batch_132
  have h134 := extend_wide (n := 133) h133 wide_batch_133
  have h135 := extend_wide (n := 134) h134 wide_batch_134
  exact h135

/-- Extend the shorter block chain by one certified block. -/
private theorem extend_upper {n : ℕ} (h : ∀ k, 133 ≤ k → k < n → upperBatch k = true)
    (hn : upperBatch n = true) : ∀ k, 133 ≤ k → k < n + 1 → upperBatch k = true := by
  intro k hl hk
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with he | he
  · exact he.symm ▸ hn
  · exact h k hl he

/-- Check the overlap in the smaller basis and continue to the final block. -/
theorem upper_batches : ∀ k, 133 ≤ k → k < 207 → upperBatch k = true := by
  have h133 : ∀ k, 133 ≤ k → k < 133 → upperBatch k = true := fun _ hl hu ↦
    False.elim (not_lt.mpr hl hu)
  have h134 := extend_upper (n := 133) h133 upper_batch_133
  have h135 := extend_upper (n := 134) h134 upper_batch_134
  have h136 := extend_upper (n := 135) h135 upper_batch_135
  have h137 := extend_upper (n := 136) h136 upper_batch_136
  have h138 := extend_upper (n := 137) h137 upper_batch_137
  have h139 := extend_upper (n := 138) h138 upper_batch_138
  have h140 := extend_upper (n := 139) h139 upper_batch_139
  have h141 := extend_upper (n := 140) h140 upper_batch_140
  have h142 := extend_upper (n := 141) h141 upper_batch_141
  have h143 := extend_upper (n := 142) h142 upper_batch_142
  have h144 := extend_upper (n := 143) h143 upper_batch_143
  have h145 := extend_upper (n := 144) h144 upper_batch_144
  have h146 := extend_upper (n := 145) h145 upper_batch_145
  have h147 := extend_upper (n := 146) h146 upper_batch_146
  have h148 := extend_upper (n := 147) h147 upper_batch_147
  have h149 := extend_upper (n := 148) h148 upper_batch_148
  have h150 := extend_upper (n := 149) h149 upper_batch_149
  have h151 := extend_upper (n := 150) h150 upper_batch_150
  have h152 := extend_upper (n := 151) h151 upper_batch_151
  have h153 := extend_upper (n := 152) h152 upper_batch_152
  have h154 := extend_upper (n := 153) h153 upper_batch_153
  have h155 := extend_upper (n := 154) h154 upper_batch_154
  have h156 := extend_upper (n := 155) h155 upper_batch_155
  have h157 := extend_upper (n := 156) h156 upper_batch_156
  have h158 := extend_upper (n := 157) h157 upper_batch_157
  have h159 := extend_upper (n := 158) h158 upper_batch_158
  have h160 := extend_upper (n := 159) h159 upper_batch_159
  have h161 := extend_upper (n := 160) h160 upper_batch_160
  have h162 := extend_upper (n := 161) h161 upper_batch_161
  have h163 := extend_upper (n := 162) h162 upper_batch_162
  have h164 := extend_upper (n := 163) h163 upper_batch_163
  have h165 := extend_upper (n := 164) h164 upper_batch_164
  have h166 := extend_upper (n := 165) h165 upper_batch_165
  have h167 := extend_upper (n := 166) h166 upper_batch_166
  have h168 := extend_upper (n := 167) h167 upper_batch_167
  have h169 := extend_upper (n := 168) h168 upper_batch_168
  have h170 := extend_upper (n := 169) h169 upper_batch_169
  have h171 := extend_upper (n := 170) h170 upper_batch_170
  have h172 := extend_upper (n := 171) h171 upper_batch_171
  have h173 := extend_upper (n := 172) h172 upper_batch_172
  have h174 := extend_upper (n := 173) h173 upper_batch_173
  have h175 := extend_upper (n := 174) h174 upper_batch_174
  have h176 := extend_upper (n := 175) h175 upper_batch_175
  have h177 := extend_upper (n := 176) h176 upper_batch_176
  have h178 := extend_upper (n := 177) h177 upper_batch_177
  have h179 := extend_upper (n := 178) h178 upper_batch_178
  have h180 := extend_upper (n := 179) h179 upper_batch_179
  have h181 := extend_upper (n := 180) h180 upper_batch_180
  have h182 := extend_upper (n := 181) h181 upper_batch_181
  have h183 := extend_upper (n := 182) h182 upper_batch_182
  have h184 := extend_upper (n := 183) h183 upper_batch_183
  have h185 := extend_upper (n := 184) h184 upper_batch_184
  have h186 := extend_upper (n := 185) h185 upper_batch_185
  have h187 := extend_upper (n := 186) h186 upper_batch_186
  have h188 := extend_upper (n := 187) h187 upper_batch_187
  have h189 := extend_upper (n := 188) h188 upper_batch_188
  have h190 := extend_upper (n := 189) h189 upper_batch_189
  have h191 := extend_upper (n := 190) h190 upper_batch_190
  have h192 := extend_upper (n := 191) h191 upper_batch_191
  have h193 := extend_upper (n := 192) h192 upper_batch_192
  have h194 := extend_upper (n := 193) h193 upper_batch_193
  have h195 := extend_upper (n := 194) h194 upper_batch_194
  have h196 := extend_upper (n := 195) h195 upper_batch_195
  have h197 := extend_upper (n := 196) h196 upper_batch_196
  have h198 := extend_upper (n := 197) h197 upper_batch_197
  have h199 := extend_upper (n := 198) h198 upper_batch_198
  have h200 := extend_upper (n := 199) h199 upper_batch_199
  have h201 := extend_upper (n := 200) h200 upper_batch_200
  have h202 := extend_upper (n := 201) h201 upper_batch_201
  have h203 := extend_upper (n := 202) h202 upper_batch_202
  have h204 := extend_upper (n := 203) h203 upper_batch_203
  have h205 := extend_upper (n := 204) h204 upper_batch_204
  have h206 := extend_upper (n := 205) h205 upper_batch_205
  have h207 := extend_upper (n := 206) h206 upper_batch_206
  exact h207

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
