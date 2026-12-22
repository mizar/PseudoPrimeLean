/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideEndpoints
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleBound
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideCenters

import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns00
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns01
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns02
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns03
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns04
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns05
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns06
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns07
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns08
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns09
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns10
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns11
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns12
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns13
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns14
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns15
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns16
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns17
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns18
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns19
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns20
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns21
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns22
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns23
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns24
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns25
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns26
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns27
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns28
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSigns29

/-! # Root boxes from the original and additional endpoint tests -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Extend a prefix of successful extra endpoint tests by one box. -/
private theorem extend_extra {n : ℕ} (hn : n < 180)
    (h : ∀ k : Fin 180, k.val < n → extraCheck k = true) (he : extraCheck ⟨n, hn⟩ = true) :
    ∀ k : Fin 180, k.val < n + 1 → extraCheck k = true := by
  intro k hk
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with ha | ha
  · exact (show k = ⟨n, hn⟩ from Fin.ext ha).symm ▸ he
  · exact h k ha

/-- All new endpoint tests succeed, by concatenating the 180 reductions. -/
theorem extra_signs (i : Fin 180) : extraCheck i = true := by
  have h0 : ∀ k : Fin 180, k.val < 0 → extraCheck k = true := fun k hk ↦
    False.elim (Nat.not_lt_zero k.val hk)
  have h1 := extend_extra (n := 0) (by decide) h0 extra_sign_0
  have h2 := extend_extra (n := 1) (by decide) h1 extra_sign_1
  have h3 := extend_extra (n := 2) (by decide) h2 extra_sign_2
  have h4 := extend_extra (n := 3) (by decide) h3 extra_sign_3
  have h5 := extend_extra (n := 4) (by decide) h4 extra_sign_4
  have h6 := extend_extra (n := 5) (by decide) h5 extra_sign_5
  have h7 := extend_extra (n := 6) (by decide) h6 extra_sign_6
  have h8 := extend_extra (n := 7) (by decide) h7 extra_sign_7
  have h9 := extend_extra (n := 8) (by decide) h8 extra_sign_8
  have h10 := extend_extra (n := 9) (by decide) h9 extra_sign_9
  have h11 := extend_extra (n := 10) (by decide) h10 extra_sign_10
  have h12 := extend_extra (n := 11) (by decide) h11 extra_sign_11
  have h13 := extend_extra (n := 12) (by decide) h12 extra_sign_12
  have h14 := extend_extra (n := 13) (by decide) h13 extra_sign_13
  have h15 := extend_extra (n := 14) (by decide) h14 extra_sign_14
  have h16 := extend_extra (n := 15) (by decide) h15 extra_sign_15
  have h17 := extend_extra (n := 16) (by decide) h16 extra_sign_16
  have h18 := extend_extra (n := 17) (by decide) h17 extra_sign_17
  have h19 := extend_extra (n := 18) (by decide) h18 extra_sign_18
  have h20 := extend_extra (n := 19) (by decide) h19 extra_sign_19
  have h21 := extend_extra (n := 20) (by decide) h20 extra_sign_20
  have h22 := extend_extra (n := 21) (by decide) h21 extra_sign_21
  have h23 := extend_extra (n := 22) (by decide) h22 extra_sign_22
  have h24 := extend_extra (n := 23) (by decide) h23 extra_sign_23
  have h25 := extend_extra (n := 24) (by decide) h24 extra_sign_24
  have h26 := extend_extra (n := 25) (by decide) h25 extra_sign_25
  have h27 := extend_extra (n := 26) (by decide) h26 extra_sign_26
  have h28 := extend_extra (n := 27) (by decide) h27 extra_sign_27
  have h29 := extend_extra (n := 28) (by decide) h28 extra_sign_28
  have h30 := extend_extra (n := 29) (by decide) h29 extra_sign_29
  have h31 := extend_extra (n := 30) (by decide) h30 extra_sign_30
  have h32 := extend_extra (n := 31) (by decide) h31 extra_sign_31
  have h33 := extend_extra (n := 32) (by decide) h32 extra_sign_32
  have h34 := extend_extra (n := 33) (by decide) h33 extra_sign_33
  have h35 := extend_extra (n := 34) (by decide) h34 extra_sign_34
  have h36 := extend_extra (n := 35) (by decide) h35 extra_sign_35
  have h37 := extend_extra (n := 36) (by decide) h36 extra_sign_36
  have h38 := extend_extra (n := 37) (by decide) h37 extra_sign_37
  have h39 := extend_extra (n := 38) (by decide) h38 extra_sign_38
  have h40 := extend_extra (n := 39) (by decide) h39 extra_sign_39
  have h41 := extend_extra (n := 40) (by decide) h40 extra_sign_40
  have h42 := extend_extra (n := 41) (by decide) h41 extra_sign_41
  have h43 := extend_extra (n := 42) (by decide) h42 extra_sign_42
  have h44 := extend_extra (n := 43) (by decide) h43 extra_sign_43
  have h45 := extend_extra (n := 44) (by decide) h44 extra_sign_44
  have h46 := extend_extra (n := 45) (by decide) h45 extra_sign_45
  have h47 := extend_extra (n := 46) (by decide) h46 extra_sign_46
  have h48 := extend_extra (n := 47) (by decide) h47 extra_sign_47
  have h49 := extend_extra (n := 48) (by decide) h48 extra_sign_48
  have h50 := extend_extra (n := 49) (by decide) h49 extra_sign_49
  have h51 := extend_extra (n := 50) (by decide) h50 extra_sign_50
  have h52 := extend_extra (n := 51) (by decide) h51 extra_sign_51
  have h53 := extend_extra (n := 52) (by decide) h52 extra_sign_52
  have h54 := extend_extra (n := 53) (by decide) h53 extra_sign_53
  have h55 := extend_extra (n := 54) (by decide) h54 extra_sign_54
  have h56 := extend_extra (n := 55) (by decide) h55 extra_sign_55
  have h57 := extend_extra (n := 56) (by decide) h56 extra_sign_56
  have h58 := extend_extra (n := 57) (by decide) h57 extra_sign_57
  have h59 := extend_extra (n := 58) (by decide) h58 extra_sign_58
  have h60 := extend_extra (n := 59) (by decide) h59 extra_sign_59
  have h61 := extend_extra (n := 60) (by decide) h60 extra_sign_60
  have h62 := extend_extra (n := 61) (by decide) h61 extra_sign_61
  have h63 := extend_extra (n := 62) (by decide) h62 extra_sign_62
  have h64 := extend_extra (n := 63) (by decide) h63 extra_sign_63
  have h65 := extend_extra (n := 64) (by decide) h64 extra_sign_64
  have h66 := extend_extra (n := 65) (by decide) h65 extra_sign_65
  have h67 := extend_extra (n := 66) (by decide) h66 extra_sign_66
  have h68 := extend_extra (n := 67) (by decide) h67 extra_sign_67
  have h69 := extend_extra (n := 68) (by decide) h68 extra_sign_68
  have h70 := extend_extra (n := 69) (by decide) h69 extra_sign_69
  have h71 := extend_extra (n := 70) (by decide) h70 extra_sign_70
  have h72 := extend_extra (n := 71) (by decide) h71 extra_sign_71
  have h73 := extend_extra (n := 72) (by decide) h72 extra_sign_72
  have h74 := extend_extra (n := 73) (by decide) h73 extra_sign_73
  have h75 := extend_extra (n := 74) (by decide) h74 extra_sign_74
  have h76 := extend_extra (n := 75) (by decide) h75 extra_sign_75
  have h77 := extend_extra (n := 76) (by decide) h76 extra_sign_76
  have h78 := extend_extra (n := 77) (by decide) h77 extra_sign_77
  have h79 := extend_extra (n := 78) (by decide) h78 extra_sign_78
  have h80 := extend_extra (n := 79) (by decide) h79 extra_sign_79
  have h81 := extend_extra (n := 80) (by decide) h80 extra_sign_80
  have h82 := extend_extra (n := 81) (by decide) h81 extra_sign_81
  have h83 := extend_extra (n := 82) (by decide) h82 extra_sign_82
  have h84 := extend_extra (n := 83) (by decide) h83 extra_sign_83
  have h85 := extend_extra (n := 84) (by decide) h84 extra_sign_84
  have h86 := extend_extra (n := 85) (by decide) h85 extra_sign_85
  have h87 := extend_extra (n := 86) (by decide) h86 extra_sign_86
  have h88 := extend_extra (n := 87) (by decide) h87 extra_sign_87
  have h89 := extend_extra (n := 88) (by decide) h88 extra_sign_88
  have h90 := extend_extra (n := 89) (by decide) h89 extra_sign_89
  have h91 := extend_extra (n := 90) (by decide) h90 extra_sign_90
  have h92 := extend_extra (n := 91) (by decide) h91 extra_sign_91
  have h93 := extend_extra (n := 92) (by decide) h92 extra_sign_92
  have h94 := extend_extra (n := 93) (by decide) h93 extra_sign_93
  have h95 := extend_extra (n := 94) (by decide) h94 extra_sign_94
  have h96 := extend_extra (n := 95) (by decide) h95 extra_sign_95
  have h97 := extend_extra (n := 96) (by decide) h96 extra_sign_96
  have h98 := extend_extra (n := 97) (by decide) h97 extra_sign_97
  have h99 := extend_extra (n := 98) (by decide) h98 extra_sign_98
  have h100 := extend_extra (n := 99) (by decide) h99 extra_sign_99
  have h101 := extend_extra (n := 100) (by decide) h100 extra_sign_100
  have h102 := extend_extra (n := 101) (by decide) h101 extra_sign_101
  have h103 := extend_extra (n := 102) (by decide) h102 extra_sign_102
  have h104 := extend_extra (n := 103) (by decide) h103 extra_sign_103
  have h105 := extend_extra (n := 104) (by decide) h104 extra_sign_104
  have h106 := extend_extra (n := 105) (by decide) h105 extra_sign_105
  have h107 := extend_extra (n := 106) (by decide) h106 extra_sign_106
  have h108 := extend_extra (n := 107) (by decide) h107 extra_sign_107
  have h109 := extend_extra (n := 108) (by decide) h108 extra_sign_108
  have h110 := extend_extra (n := 109) (by decide) h109 extra_sign_109
  have h111 := extend_extra (n := 110) (by decide) h110 extra_sign_110
  have h112 := extend_extra (n := 111) (by decide) h111 extra_sign_111
  have h113 := extend_extra (n := 112) (by decide) h112 extra_sign_112
  have h114 := extend_extra (n := 113) (by decide) h113 extra_sign_113
  have h115 := extend_extra (n := 114) (by decide) h114 extra_sign_114
  have h116 := extend_extra (n := 115) (by decide) h115 extra_sign_115
  have h117 := extend_extra (n := 116) (by decide) h116 extra_sign_116
  have h118 := extend_extra (n := 117) (by decide) h117 extra_sign_117
  have h119 := extend_extra (n := 118) (by decide) h118 extra_sign_118
  have h120 := extend_extra (n := 119) (by decide) h119 extra_sign_119
  have h121 := extend_extra (n := 120) (by decide) h120 extra_sign_120
  have h122 := extend_extra (n := 121) (by decide) h121 extra_sign_121
  have h123 := extend_extra (n := 122) (by decide) h122 extra_sign_122
  have h124 := extend_extra (n := 123) (by decide) h123 extra_sign_123
  have h125 := extend_extra (n := 124) (by decide) h124 extra_sign_124
  have h126 := extend_extra (n := 125) (by decide) h125 extra_sign_125
  have h127 := extend_extra (n := 126) (by decide) h126 extra_sign_126
  have h128 := extend_extra (n := 127) (by decide) h127 extra_sign_127
  have h129 := extend_extra (n := 128) (by decide) h128 extra_sign_128
  have h130 := extend_extra (n := 129) (by decide) h129 extra_sign_129
  have h131 := extend_extra (n := 130) (by decide) h130 extra_sign_130
  have h132 := extend_extra (n := 131) (by decide) h131 extra_sign_131
  have h133 := extend_extra (n := 132) (by decide) h132 extra_sign_132
  have h134 := extend_extra (n := 133) (by decide) h133 extra_sign_133
  have h135 := extend_extra (n := 134) (by decide) h134 extra_sign_134
  have h136 := extend_extra (n := 135) (by decide) h135 extra_sign_135
  have h137 := extend_extra (n := 136) (by decide) h136 extra_sign_136
  have h138 := extend_extra (n := 137) (by decide) h137 extra_sign_137
  have h139 := extend_extra (n := 138) (by decide) h138 extra_sign_138
  have h140 := extend_extra (n := 139) (by decide) h139 extra_sign_139
  have h141 := extend_extra (n := 140) (by decide) h140 extra_sign_140
  have h142 := extend_extra (n := 141) (by decide) h141 extra_sign_141
  have h143 := extend_extra (n := 142) (by decide) h142 extra_sign_142
  have h144 := extend_extra (n := 143) (by decide) h143 extra_sign_143
  have h145 := extend_extra (n := 144) (by decide) h144 extra_sign_144
  have h146 := extend_extra (n := 145) (by decide) h145 extra_sign_145
  have h147 := extend_extra (n := 146) (by decide) h146 extra_sign_146
  have h148 := extend_extra (n := 147) (by decide) h147 extra_sign_147
  have h149 := extend_extra (n := 148) (by decide) h148 extra_sign_148
  have h150 := extend_extra (n := 149) (by decide) h149 extra_sign_149
  have h151 := extend_extra (n := 150) (by decide) h150 extra_sign_150
  have h152 := extend_extra (n := 151) (by decide) h151 extra_sign_151
  have h153 := extend_extra (n := 152) (by decide) h152 extra_sign_152
  have h154 := extend_extra (n := 153) (by decide) h153 extra_sign_153
  have h155 := extend_extra (n := 154) (by decide) h154 extra_sign_154
  have h156 := extend_extra (n := 155) (by decide) h155 extra_sign_155
  have h157 := extend_extra (n := 156) (by decide) h156 extra_sign_156
  have h158 := extend_extra (n := 157) (by decide) h157 extra_sign_157
  have h159 := extend_extra (n := 158) (by decide) h158 extra_sign_158
  have h160 := extend_extra (n := 159) (by decide) h159 extra_sign_159
  have h161 := extend_extra (n := 160) (by decide) h160 extra_sign_160
  have h162 := extend_extra (n := 161) (by decide) h161 extra_sign_161
  have h163 := extend_extra (n := 162) (by decide) h162 extra_sign_162
  have h164 := extend_extra (n := 163) (by decide) h163 extra_sign_163
  have h165 := extend_extra (n := 164) (by decide) h164 extra_sign_164
  have h166 := extend_extra (n := 165) (by decide) h165 extra_sign_165
  have h167 := extend_extra (n := 166) (by decide) h166 extra_sign_166
  have h168 := extend_extra (n := 167) (by decide) h167 extra_sign_167
  have h169 := extend_extra (n := 168) (by decide) h168 extra_sign_168
  have h170 := extend_extra (n := 169) (by decide) h169 extra_sign_169
  have h171 := extend_extra (n := 170) (by decide) h170 extra_sign_170
  have h172 := extend_extra (n := 171) (by decide) h171 extra_sign_171
  have h173 := extend_extra (n := 172) (by decide) h172 extra_sign_172
  have h174 := extend_extra (n := 173) (by decide) h173 extra_sign_173
  have h175 := extend_extra (n := 174) (by decide) h174 extra_sign_174
  have h176 := extend_extra (n := 175) (by decide) h175 extra_sign_175
  have h177 := extend_extra (n := 176) (by decide) h176 extra_sign_176
  have h178 := extend_extra (n := 177) (by decide) h177 extra_sign_177
  have h179 := extend_extra (n := 178) (by decide) h178 extra_sign_178
  have h180 := extend_extra (n := 179) (by decide) h179 extra_sign_179
  exact h180 i i.isLt

/-- Recover the original 300 root intervals from the already checked
signs. This avoids repeating any of their power sums. -/
private theorem original_roots : TriangleRoots := by
  apply triangle_roots_of_endpoints
  apply triangle_endpoints_of_em8
  intro i
  obtain ⟨p, q, hp, hq, hd⟩ := triangle_power_test i (triangle_signs i)
  obtain ⟨hl, hu⟩ := triangle_coefficients i
  exact triangle_test_of_powers hp hq hl hu hd

/-- Split at index 300. The first branch uses the original root boxes,
and the second branch uses the new endpoint tests. -/
theorem wide_roots_of_signs (h : ∀ i, extraCheck i = true) : WideRoots := by
  intro i
  by_cases hi : i.val < 300
  · have he : wideCenter i = triangleCenter ⟨i.val, hi⟩ := by rw [wideCenter, dite_eq_left hi]
    rw [he]
    exact original_roots _
  · let j : Fin 180 := ⟨i.val - 300, Nat.sub_lt_iff_lt_add (le_of_not_gt hi) |>.mpr i.isLt⟩
    have he : extraCenter j = wideCenter i := by
      unfold extraCenter
      exact congrArg wideCenter (Fin.ext (Nat.add_sub_of_le (le_of_not_gt hi)))
    rw [← he]
    exact extra_root j (h j)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
