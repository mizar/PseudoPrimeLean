/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSineGrid
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleInteger
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns00
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns01
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns02
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns03
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns04
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns05
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns06
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns07
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns08
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns09
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns10
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns11
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns12
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns13
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns14
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns15
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns16
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns17
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns18
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns19
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns20
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns21
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns22
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns23
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns24
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns25
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns26
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns27
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns28
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleSigns29

/-! # Uniform Chebyshev psi estimate with linear coefficient 6.649 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Extend a verified prefix by one dot test. Equality of the indices
follows from the upper bound and the failure of the previous bound. -/
private theorem extend_sign {n : ℕ} (hn : n < 300)
    (h : ∀ k : Fin 300, k.val < n → endpointCheck k = true) (he : endpointCheck ⟨n, hn⟩ = true) :
    ∀ k : Fin 300, k.val < n + 1 → endpointCheck k = true := by
  intro k hk
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with ha | ha
  · exact (show k = ⟨n, hn⟩ from Fin.ext ha).symm ▸ he
  · exact h k ha

/-- The first 150 reductions verify the initial half of the table. -/
private theorem first_signs : ∀ k : Fin 300, k.val < 150 → endpointCheck k = true := by
  have h0 : ∀ k : Fin 300, k.val < 0 → endpointCheck k = true := fun k hk ↦
    False.elim (Nat.not_lt_zero k.val hk)
  have h1 := extend_sign (n := 0) (by decide) h0 endpoint_0
  have h2 := extend_sign (n := 1) (by decide) h1 endpoint_1
  have h3 := extend_sign (n := 2) (by decide) h2 endpoint_2
  have h4 := extend_sign (n := 3) (by decide) h3 endpoint_3
  have h5 := extend_sign (n := 4) (by decide) h4 endpoint_4
  have h6 := extend_sign (n := 5) (by decide) h5 endpoint_5
  have h7 := extend_sign (n := 6) (by decide) h6 endpoint_6
  have h8 := extend_sign (n := 7) (by decide) h7 endpoint_7
  have h9 := extend_sign (n := 8) (by decide) h8 endpoint_8
  have h10 := extend_sign (n := 9) (by decide) h9 endpoint_9
  have h11 := extend_sign (n := 10) (by decide) h10 endpoint_10
  have h12 := extend_sign (n := 11) (by decide) h11 endpoint_11
  have h13 := extend_sign (n := 12) (by decide) h12 endpoint_12
  have h14 := extend_sign (n := 13) (by decide) h13 endpoint_13
  have h15 := extend_sign (n := 14) (by decide) h14 endpoint_14
  have h16 := extend_sign (n := 15) (by decide) h15 endpoint_15
  have h17 := extend_sign (n := 16) (by decide) h16 endpoint_16
  have h18 := extend_sign (n := 17) (by decide) h17 endpoint_17
  have h19 := extend_sign (n := 18) (by decide) h18 endpoint_18
  have h20 := extend_sign (n := 19) (by decide) h19 endpoint_19
  have h21 := extend_sign (n := 20) (by decide) h20 endpoint_20
  have h22 := extend_sign (n := 21) (by decide) h21 endpoint_21
  have h23 := extend_sign (n := 22) (by decide) h22 endpoint_22
  have h24 := extend_sign (n := 23) (by decide) h23 endpoint_23
  have h25 := extend_sign (n := 24) (by decide) h24 endpoint_24
  have h26 := extend_sign (n := 25) (by decide) h25 endpoint_25
  have h27 := extend_sign (n := 26) (by decide) h26 endpoint_26
  have h28 := extend_sign (n := 27) (by decide) h27 endpoint_27
  have h29 := extend_sign (n := 28) (by decide) h28 endpoint_28
  have h30 := extend_sign (n := 29) (by decide) h29 endpoint_29
  have h31 := extend_sign (n := 30) (by decide) h30 endpoint_30
  have h32 := extend_sign (n := 31) (by decide) h31 endpoint_31
  have h33 := extend_sign (n := 32) (by decide) h32 endpoint_32
  have h34 := extend_sign (n := 33) (by decide) h33 endpoint_33
  have h35 := extend_sign (n := 34) (by decide) h34 endpoint_34
  have h36 := extend_sign (n := 35) (by decide) h35 endpoint_35
  have h37 := extend_sign (n := 36) (by decide) h36 endpoint_36
  have h38 := extend_sign (n := 37) (by decide) h37 endpoint_37
  have h39 := extend_sign (n := 38) (by decide) h38 endpoint_38
  have h40 := extend_sign (n := 39) (by decide) h39 endpoint_39
  have h41 := extend_sign (n := 40) (by decide) h40 endpoint_40
  have h42 := extend_sign (n := 41) (by decide) h41 endpoint_41
  have h43 := extend_sign (n := 42) (by decide) h42 endpoint_42
  have h44 := extend_sign (n := 43) (by decide) h43 endpoint_43
  have h45 := extend_sign (n := 44) (by decide) h44 endpoint_44
  have h46 := extend_sign (n := 45) (by decide) h45 endpoint_45
  have h47 := extend_sign (n := 46) (by decide) h46 endpoint_46
  have h48 := extend_sign (n := 47) (by decide) h47 endpoint_47
  have h49 := extend_sign (n := 48) (by decide) h48 endpoint_48
  have h50 := extend_sign (n := 49) (by decide) h49 endpoint_49
  have h51 := extend_sign (n := 50) (by decide) h50 endpoint_50
  have h52 := extend_sign (n := 51) (by decide) h51 endpoint_51
  have h53 := extend_sign (n := 52) (by decide) h52 endpoint_52
  have h54 := extend_sign (n := 53) (by decide) h53 endpoint_53
  have h55 := extend_sign (n := 54) (by decide) h54 endpoint_54
  have h56 := extend_sign (n := 55) (by decide) h55 endpoint_55
  have h57 := extend_sign (n := 56) (by decide) h56 endpoint_56
  have h58 := extend_sign (n := 57) (by decide) h57 endpoint_57
  have h59 := extend_sign (n := 58) (by decide) h58 endpoint_58
  have h60 := extend_sign (n := 59) (by decide) h59 endpoint_59
  have h61 := extend_sign (n := 60) (by decide) h60 endpoint_60
  have h62 := extend_sign (n := 61) (by decide) h61 endpoint_61
  have h63 := extend_sign (n := 62) (by decide) h62 endpoint_62
  have h64 := extend_sign (n := 63) (by decide) h63 endpoint_63
  have h65 := extend_sign (n := 64) (by decide) h64 endpoint_64
  have h66 := extend_sign (n := 65) (by decide) h65 endpoint_65
  have h67 := extend_sign (n := 66) (by decide) h66 endpoint_66
  have h68 := extend_sign (n := 67) (by decide) h67 endpoint_67
  have h69 := extend_sign (n := 68) (by decide) h68 endpoint_68
  have h70 := extend_sign (n := 69) (by decide) h69 endpoint_69
  have h71 := extend_sign (n := 70) (by decide) h70 endpoint_70
  have h72 := extend_sign (n := 71) (by decide) h71 endpoint_71
  have h73 := extend_sign (n := 72) (by decide) h72 endpoint_72
  have h74 := extend_sign (n := 73) (by decide) h73 endpoint_73
  have h75 := extend_sign (n := 74) (by decide) h74 endpoint_74
  have h76 := extend_sign (n := 75) (by decide) h75 endpoint_75
  have h77 := extend_sign (n := 76) (by decide) h76 endpoint_76
  have h78 := extend_sign (n := 77) (by decide) h77 endpoint_77
  have h79 := extend_sign (n := 78) (by decide) h78 endpoint_78
  have h80 := extend_sign (n := 79) (by decide) h79 endpoint_79
  have h81 := extend_sign (n := 80) (by decide) h80 endpoint_80
  have h82 := extend_sign (n := 81) (by decide) h81 endpoint_81
  have h83 := extend_sign (n := 82) (by decide) h82 endpoint_82
  have h84 := extend_sign (n := 83) (by decide) h83 endpoint_83
  have h85 := extend_sign (n := 84) (by decide) h84 endpoint_84
  have h86 := extend_sign (n := 85) (by decide) h85 endpoint_85
  have h87 := extend_sign (n := 86) (by decide) h86 endpoint_86
  have h88 := extend_sign (n := 87) (by decide) h87 endpoint_87
  have h89 := extend_sign (n := 88) (by decide) h88 endpoint_88
  have h90 := extend_sign (n := 89) (by decide) h89 endpoint_89
  have h91 := extend_sign (n := 90) (by decide) h90 endpoint_90
  have h92 := extend_sign (n := 91) (by decide) h91 endpoint_91
  have h93 := extend_sign (n := 92) (by decide) h92 endpoint_92
  have h94 := extend_sign (n := 93) (by decide) h93 endpoint_93
  have h95 := extend_sign (n := 94) (by decide) h94 endpoint_94
  have h96 := extend_sign (n := 95) (by decide) h95 endpoint_95
  have h97 := extend_sign (n := 96) (by decide) h96 endpoint_96
  have h98 := extend_sign (n := 97) (by decide) h97 endpoint_97
  have h99 := extend_sign (n := 98) (by decide) h98 endpoint_98
  have h100 := extend_sign (n := 99) (by decide) h99 endpoint_99
  have h101 := extend_sign (n := 100) (by decide) h100 endpoint_100
  have h102 := extend_sign (n := 101) (by decide) h101 endpoint_101
  have h103 := extend_sign (n := 102) (by decide) h102 endpoint_102
  have h104 := extend_sign (n := 103) (by decide) h103 endpoint_103
  have h105 := extend_sign (n := 104) (by decide) h104 endpoint_104
  have h106 := extend_sign (n := 105) (by decide) h105 endpoint_105
  have h107 := extend_sign (n := 106) (by decide) h106 endpoint_106
  have h108 := extend_sign (n := 107) (by decide) h107 endpoint_107
  have h109 := extend_sign (n := 108) (by decide) h108 endpoint_108
  have h110 := extend_sign (n := 109) (by decide) h109 endpoint_109
  have h111 := extend_sign (n := 110) (by decide) h110 endpoint_110
  have h112 := extend_sign (n := 111) (by decide) h111 endpoint_111
  have h113 := extend_sign (n := 112) (by decide) h112 endpoint_112
  have h114 := extend_sign (n := 113) (by decide) h113 endpoint_113
  have h115 := extend_sign (n := 114) (by decide) h114 endpoint_114
  have h116 := extend_sign (n := 115) (by decide) h115 endpoint_115
  have h117 := extend_sign (n := 116) (by decide) h116 endpoint_116
  have h118 := extend_sign (n := 117) (by decide) h117 endpoint_117
  have h119 := extend_sign (n := 118) (by decide) h118 endpoint_118
  have h120 := extend_sign (n := 119) (by decide) h119 endpoint_119
  have h121 := extend_sign (n := 120) (by decide) h120 endpoint_120
  have h122 := extend_sign (n := 121) (by decide) h121 endpoint_121
  have h123 := extend_sign (n := 122) (by decide) h122 endpoint_122
  have h124 := extend_sign (n := 123) (by decide) h123 endpoint_123
  have h125 := extend_sign (n := 124) (by decide) h124 endpoint_124
  have h126 := extend_sign (n := 125) (by decide) h125 endpoint_125
  have h127 := extend_sign (n := 126) (by decide) h126 endpoint_126
  have h128 := extend_sign (n := 127) (by decide) h127 endpoint_127
  have h129 := extend_sign (n := 128) (by decide) h128 endpoint_128
  have h130 := extend_sign (n := 129) (by decide) h129 endpoint_129
  have h131 := extend_sign (n := 130) (by decide) h130 endpoint_130
  have h132 := extend_sign (n := 131) (by decide) h131 endpoint_131
  have h133 := extend_sign (n := 132) (by decide) h132 endpoint_132
  have h134 := extend_sign (n := 133) (by decide) h133 endpoint_133
  have h135 := extend_sign (n := 134) (by decide) h134 endpoint_134
  have h136 := extend_sign (n := 135) (by decide) h135 endpoint_135
  have h137 := extend_sign (n := 136) (by decide) h136 endpoint_136
  have h138 := extend_sign (n := 137) (by decide) h137 endpoint_137
  have h139 := extend_sign (n := 138) (by decide) h138 endpoint_138
  have h140 := extend_sign (n := 139) (by decide) h139 endpoint_139
  have h141 := extend_sign (n := 140) (by decide) h140 endpoint_140
  have h142 := extend_sign (n := 141) (by decide) h141 endpoint_141
  have h143 := extend_sign (n := 142) (by decide) h142 endpoint_142
  have h144 := extend_sign (n := 143) (by decide) h143 endpoint_143
  have h145 := extend_sign (n := 144) (by decide) h144 endpoint_144
  have h146 := extend_sign (n := 145) (by decide) h145 endpoint_145
  have h147 := extend_sign (n := 146) (by decide) h146 endpoint_146
  have h148 := extend_sign (n := 147) (by decide) h147 endpoint_147
  have h149 := extend_sign (n := 148) (by decide) h148 endpoint_148
  have h150 := extend_sign (n := 149) (by decide) h149 endpoint_149
  exact h150

/-- All 300 endpoint pairs pass the rational dot test. Combine the
individual integer reductions using the exact evaluator identity. -/
theorem triangle_signs (i : Fin 300) : triangleCheck (triangleCenter i) = true := by
  rw [← endpoint_check_eq]
  have h150 := first_signs
  have h151 := extend_sign (n := 150) (by decide) h150 endpoint_150
  have h152 := extend_sign (n := 151) (by decide) h151 endpoint_151
  have h153 := extend_sign (n := 152) (by decide) h152 endpoint_152
  have h154 := extend_sign (n := 153) (by decide) h153 endpoint_153
  have h155 := extend_sign (n := 154) (by decide) h154 endpoint_154
  have h156 := extend_sign (n := 155) (by decide) h155 endpoint_155
  have h157 := extend_sign (n := 156) (by decide) h156 endpoint_156
  have h158 := extend_sign (n := 157) (by decide) h157 endpoint_157
  have h159 := extend_sign (n := 158) (by decide) h158 endpoint_158
  have h160 := extend_sign (n := 159) (by decide) h159 endpoint_159
  have h161 := extend_sign (n := 160) (by decide) h160 endpoint_160
  have h162 := extend_sign (n := 161) (by decide) h161 endpoint_161
  have h163 := extend_sign (n := 162) (by decide) h162 endpoint_162
  have h164 := extend_sign (n := 163) (by decide) h163 endpoint_163
  have h165 := extend_sign (n := 164) (by decide) h164 endpoint_164
  have h166 := extend_sign (n := 165) (by decide) h165 endpoint_165
  have h167 := extend_sign (n := 166) (by decide) h166 endpoint_166
  have h168 := extend_sign (n := 167) (by decide) h167 endpoint_167
  have h169 := extend_sign (n := 168) (by decide) h168 endpoint_168
  have h170 := extend_sign (n := 169) (by decide) h169 endpoint_169
  have h171 := extend_sign (n := 170) (by decide) h170 endpoint_170
  have h172 := extend_sign (n := 171) (by decide) h171 endpoint_171
  have h173 := extend_sign (n := 172) (by decide) h172 endpoint_172
  have h174 := extend_sign (n := 173) (by decide) h173 endpoint_173
  have h175 := extend_sign (n := 174) (by decide) h174 endpoint_174
  have h176 := extend_sign (n := 175) (by decide) h175 endpoint_175
  have h177 := extend_sign (n := 176) (by decide) h176 endpoint_176
  have h178 := extend_sign (n := 177) (by decide) h177 endpoint_177
  have h179 := extend_sign (n := 178) (by decide) h178 endpoint_178
  have h180 := extend_sign (n := 179) (by decide) h179 endpoint_179
  have h181 := extend_sign (n := 180) (by decide) h180 endpoint_180
  have h182 := extend_sign (n := 181) (by decide) h181 endpoint_181
  have h183 := extend_sign (n := 182) (by decide) h182 endpoint_182
  have h184 := extend_sign (n := 183) (by decide) h183 endpoint_183
  have h185 := extend_sign (n := 184) (by decide) h184 endpoint_184
  have h186 := extend_sign (n := 185) (by decide) h185 endpoint_185
  have h187 := extend_sign (n := 186) (by decide) h186 endpoint_186
  have h188 := extend_sign (n := 187) (by decide) h187 endpoint_187
  have h189 := extend_sign (n := 188) (by decide) h188 endpoint_188
  have h190 := extend_sign (n := 189) (by decide) h189 endpoint_189
  have h191 := extend_sign (n := 190) (by decide) h190 endpoint_190
  have h192 := extend_sign (n := 191) (by decide) h191 endpoint_191
  have h193 := extend_sign (n := 192) (by decide) h192 endpoint_192
  have h194 := extend_sign (n := 193) (by decide) h193 endpoint_193
  have h195 := extend_sign (n := 194) (by decide) h194 endpoint_194
  have h196 := extend_sign (n := 195) (by decide) h195 endpoint_195
  have h197 := extend_sign (n := 196) (by decide) h196 endpoint_196
  have h198 := extend_sign (n := 197) (by decide) h197 endpoint_197
  have h199 := extend_sign (n := 198) (by decide) h198 endpoint_198
  have h200 := extend_sign (n := 199) (by decide) h199 endpoint_199
  have h201 := extend_sign (n := 200) (by decide) h200 endpoint_200
  have h202 := extend_sign (n := 201) (by decide) h201 endpoint_201
  have h203 := extend_sign (n := 202) (by decide) h202 endpoint_202
  have h204 := extend_sign (n := 203) (by decide) h203 endpoint_203
  have h205 := extend_sign (n := 204) (by decide) h204 endpoint_204
  have h206 := extend_sign (n := 205) (by decide) h205 endpoint_205
  have h207 := extend_sign (n := 206) (by decide) h206 endpoint_206
  have h208 := extend_sign (n := 207) (by decide) h207 endpoint_207
  have h209 := extend_sign (n := 208) (by decide) h208 endpoint_208
  have h210 := extend_sign (n := 209) (by decide) h209 endpoint_209
  have h211 := extend_sign (n := 210) (by decide) h210 endpoint_210
  have h212 := extend_sign (n := 211) (by decide) h211 endpoint_211
  have h213 := extend_sign (n := 212) (by decide) h212 endpoint_212
  have h214 := extend_sign (n := 213) (by decide) h213 endpoint_213
  have h215 := extend_sign (n := 214) (by decide) h214 endpoint_214
  have h216 := extend_sign (n := 215) (by decide) h215 endpoint_215
  have h217 := extend_sign (n := 216) (by decide) h216 endpoint_216
  have h218 := extend_sign (n := 217) (by decide) h217 endpoint_217
  have h219 := extend_sign (n := 218) (by decide) h218 endpoint_218
  have h220 := extend_sign (n := 219) (by decide) h219 endpoint_219
  have h221 := extend_sign (n := 220) (by decide) h220 endpoint_220
  have h222 := extend_sign (n := 221) (by decide) h221 endpoint_221
  have h223 := extend_sign (n := 222) (by decide) h222 endpoint_222
  have h224 := extend_sign (n := 223) (by decide) h223 endpoint_223
  have h225 := extend_sign (n := 224) (by decide) h224 endpoint_224
  have h226 := extend_sign (n := 225) (by decide) h225 endpoint_225
  have h227 := extend_sign (n := 226) (by decide) h226 endpoint_226
  have h228 := extend_sign (n := 227) (by decide) h227 endpoint_227
  have h229 := extend_sign (n := 228) (by decide) h228 endpoint_228
  have h230 := extend_sign (n := 229) (by decide) h229 endpoint_229
  have h231 := extend_sign (n := 230) (by decide) h230 endpoint_230
  have h232 := extend_sign (n := 231) (by decide) h231 endpoint_231
  have h233 := extend_sign (n := 232) (by decide) h232 endpoint_232
  have h234 := extend_sign (n := 233) (by decide) h233 endpoint_233
  have h235 := extend_sign (n := 234) (by decide) h234 endpoint_234
  have h236 := extend_sign (n := 235) (by decide) h235 endpoint_235
  have h237 := extend_sign (n := 236) (by decide) h236 endpoint_236
  have h238 := extend_sign (n := 237) (by decide) h237 endpoint_237
  have h239 := extend_sign (n := 238) (by decide) h238 endpoint_238
  have h240 := extend_sign (n := 239) (by decide) h239 endpoint_239
  have h241 := extend_sign (n := 240) (by decide) h240 endpoint_240
  have h242 := extend_sign (n := 241) (by decide) h241 endpoint_241
  have h243 := extend_sign (n := 242) (by decide) h242 endpoint_242
  have h244 := extend_sign (n := 243) (by decide) h243 endpoint_243
  have h245 := extend_sign (n := 244) (by decide) h244 endpoint_244
  have h246 := extend_sign (n := 245) (by decide) h245 endpoint_245
  have h247 := extend_sign (n := 246) (by decide) h246 endpoint_246
  have h248 := extend_sign (n := 247) (by decide) h247 endpoint_247
  have h249 := extend_sign (n := 248) (by decide) h248 endpoint_248
  have h250 := extend_sign (n := 249) (by decide) h249 endpoint_249
  have h251 := extend_sign (n := 250) (by decide) h250 endpoint_250
  have h252 := extend_sign (n := 251) (by decide) h251 endpoint_251
  have h253 := extend_sign (n := 252) (by decide) h252 endpoint_252
  have h254 := extend_sign (n := 253) (by decide) h253 endpoint_253
  have h255 := extend_sign (n := 254) (by decide) h254 endpoint_254
  have h256 := extend_sign (n := 255) (by decide) h255 endpoint_255
  have h257 := extend_sign (n := 256) (by decide) h256 endpoint_256
  have h258 := extend_sign (n := 257) (by decide) h257 endpoint_257
  have h259 := extend_sign (n := 258) (by decide) h258 endpoint_258
  have h260 := extend_sign (n := 259) (by decide) h259 endpoint_259
  have h261 := extend_sign (n := 260) (by decide) h260 endpoint_260
  have h262 := extend_sign (n := 261) (by decide) h261 endpoint_261
  have h263 := extend_sign (n := 262) (by decide) h262 endpoint_262
  have h264 := extend_sign (n := 263) (by decide) h263 endpoint_263
  have h265 := extend_sign (n := 264) (by decide) h264 endpoint_264
  have h266 := extend_sign (n := 265) (by decide) h265 endpoint_265
  have h267 := extend_sign (n := 266) (by decide) h266 endpoint_266
  have h268 := extend_sign (n := 267) (by decide) h267 endpoint_267
  have h269 := extend_sign (n := 268) (by decide) h268 endpoint_268
  have h270 := extend_sign (n := 269) (by decide) h269 endpoint_269
  have h271 := extend_sign (n := 270) (by decide) h270 endpoint_270
  have h272 := extend_sign (n := 271) (by decide) h271 endpoint_271
  have h273 := extend_sign (n := 272) (by decide) h272 endpoint_272
  have h274 := extend_sign (n := 273) (by decide) h273 endpoint_273
  have h275 := extend_sign (n := 274) (by decide) h274 endpoint_274
  have h276 := extend_sign (n := 275) (by decide) h275 endpoint_275
  have h277 := extend_sign (n := 276) (by decide) h276 endpoint_276
  have h278 := extend_sign (n := 277) (by decide) h277 endpoint_277
  have h279 := extend_sign (n := 278) (by decide) h278 endpoint_278
  have h280 := extend_sign (n := 279) (by decide) h279 endpoint_279
  have h281 := extend_sign (n := 280) (by decide) h280 endpoint_280
  have h282 := extend_sign (n := 281) (by decide) h281 endpoint_281
  have h283 := extend_sign (n := 282) (by decide) h282 endpoint_282
  have h284 := extend_sign (n := 283) (by decide) h283 endpoint_283
  have h285 := extend_sign (n := 284) (by decide) h284 endpoint_284
  have h286 := extend_sign (n := 285) (by decide) h285 endpoint_285
  have h287 := extend_sign (n := 286) (by decide) h286 endpoint_286
  have h288 := extend_sign (n := 287) (by decide) h287 endpoint_287
  have h289 := extend_sign (n := 288) (by decide) h288 endpoint_288
  have h290 := extend_sign (n := 289) (by decide) h289 endpoint_289
  have h291 := extend_sign (n := 290) (by decide) h290 endpoint_290
  have h292 := extend_sign (n := 291) (by decide) h291 endpoint_291
  have h293 := extend_sign (n := 292) (by decide) h292 endpoint_292
  have h294 := extend_sign (n := 293) (by decide) h293 endpoint_293
  have h295 := extend_sign (n := 294) (by decide) h294 endpoint_294
  have h296 := extend_sign (n := 295) (by decide) h295 endpoint_295
  have h297 := extend_sign (n := 296) (by decide) h296 endpoint_296
  have h298 := extend_sign (n := 297) (by decide) h297 endpoint_297
  have h299 := extend_sign (n := 298) (by decide) h298 endpoint_298
  have h300 := extend_sign (n := 299) (by decide) h299 endpoint_299
  exact h300 i i.isLt

/-- Under RH, for every real x ≥ 101 the normalized error in Chebyshev's
psi is bounded by the minimum of the sharp constant shift and the bound
with linear coefficient 6.649. Use the verified endpoint signs and sine
grid to discharge the remaining conditions in the triangular average. -/
theorem psi_sinc_6649_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.649 (Real.log x)) := by
  exact psi_6649_of_signs hRH hx triangle_signs

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
