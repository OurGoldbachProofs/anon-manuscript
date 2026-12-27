module
public import EffectiveModularCurvesAndIsogenies.LevelDataA

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
theorem level_101 : Rows 101 102 2 0 2 := row_power 101 1 (by norm_num) (by decide)
theorem level_102 : Rows 102 216 0 0 8 := by
  have h := row_product level_2 level_51 (by decide) (by decide) (by decide)
  exact h
theorem level_103 : Rows 103 104 0 2 2 := row_power 103 1 (by norm_num) (by decide)
theorem level_104 : Rows 104 168 0 0 8 := by
  have h := row_product level_8 level_13 (by decide) (by decide) (by decide)
  exact h
theorem level_105 : Rows 105 192 0 0 8 := by
  have h := row_product level_3 level_35 (by decide) (by decide) (by decide)
  exact h
theorem level_106 : Rows 106 162 2 0 4 := by
  have h := row_product level_2 level_53 (by decide) (by decide) (by decide)
  exact h
theorem level_107 : Rows 107 108 0 0 2 := row_power 107 1 (by norm_num) (by decide)
theorem level_108 : Rows 108 216 0 0 18 := by
  have h := row_product level_4 level_27 (by decide) (by decide) (by decide)
  exact h
theorem level_109 : Rows 109 110 2 2 2 := row_power 109 1 (by norm_num) (by decide)
theorem level_110 : Rows 110 216 0 0 8 := by
  have h := row_product level_2 level_55 (by decide) (by decide) (by decide)
  exact h
theorem level_111 : Rows 111 152 0 2 4 := by
  have h := row_product level_3 level_37 (by decide) (by decide) (by decide)
  exact h
theorem level_112 : Rows 112 192 0 0 12 := by
  have h := row_product level_16 level_7 (by decide) (by decide) (by decide)
  exact h
theorem level_113 : Rows 113 114 2 0 2 := row_power 113 1 (by norm_num) (by decide)
theorem level_114 : Rows 114 240 0 0 8 := by
  have h := row_product level_2 level_57 (by decide) (by decide) (by decide)
  exact h
theorem level_115 : Rows 115 144 0 0 4 := by
  have h := row_product level_5 level_23 (by decide) (by decide) (by decide)
  exact h
theorem level_116 : Rows 116 180 0 0 6 := by
  have h := row_product level_4 level_29 (by decide) (by decide) (by decide)
  exact h
theorem level_117 : Rows 117 168 0 0 8 := by
  have h := row_product level_9 level_13 (by decide) (by decide) (by decide)
  exact h
theorem level_118 : Rows 118 180 0 0 4 := by
  have h := row_product level_2 level_59 (by decide) (by decide) (by decide)
  exact h
theorem level_119 : Rows 119 144 0 0 4 := by
  have h := row_product level_7 level_17 (by decide) (by decide) (by decide)
  exact h
theorem level_120 : Rows 120 288 0 0 16 := by
  have h := row_product level_8 level_15 (by decide) (by decide) (by decide)
  exact h
theorem level_121 : Rows 121 132 0 0 12 := row_power 11 2 (by norm_num) (by decide)
theorem level_122 : Rows 122 186 2 0 4 := by
  have h := row_product level_2 level_61 (by decide) (by decide) (by decide)
  exact h
theorem level_123 : Rows 123 168 0 0 4 := by
  have h := row_product level_3 level_41 (by decide) (by decide) (by decide)
  exact h
theorem level_124 : Rows 124 192 0 0 6 := by
  have h := row_product level_4 level_31 (by decide) (by decide) (by decide)
  exact h
theorem level_125 : Rows 125 150 2 0 10 := row_power 5 3 (by norm_num) (by decide)
theorem level_126 : Rows 126 288 0 0 16 := by
  have h := row_product level_2 level_63 (by decide) (by decide) (by decide)
  exact h
theorem level_127 : Rows 127 128 0 2 2 := row_power 127 1 (by norm_num) (by decide)
theorem level_128 : Rows 128 192 0 0 16 := row_power 2 7 (by norm_num) (by decide)
theorem level_129 : Rows 129 176 0 2 4 := by
  have h := row_product level_3 level_43 (by decide) (by decide) (by decide)
  exact h
theorem level_130 : Rows 130 252 4 0 8 := by
  have h := row_product level_2 level_65 (by decide) (by decide) (by decide)
  exact h
theorem level_131 : Rows 131 132 0 0 2 := row_power 131 1 (by norm_num) (by decide)
theorem level_132 : Rows 132 288 0 0 12 := by
  have h := row_product level_4 level_33 (by decide) (by decide) (by decide)
  exact h
theorem level_133 : Rows 133 160 0 4 4 := by
  have h := row_product level_7 level_19 (by decide) (by decide) (by decide)
  exact h
theorem level_134 : Rows 134 204 0 0 4 := by
  have h := row_product level_2 level_67 (by decide) (by decide) (by decide)
  exact h
theorem level_135 : Rows 135 216 0 0 12 := by
  have h := row_product level_27 level_5 (by decide) (by decide) (by decide)
  exact h
theorem level_136 : Rows 136 216 0 0 8 := by
  have h := row_product level_8 level_17 (by decide) (by decide) (by decide)
  exact h
theorem level_137 : Rows 137 138 2 0 2 := row_power 137 1 (by norm_num) (by decide)
theorem level_138 : Rows 138 288 0 0 8 := by
  have h := row_product level_2 level_69 (by decide) (by decide) (by decide)
  exact h
theorem level_139 : Rows 139 140 0 2 2 := row_power 139 1 (by norm_num) (by decide)
theorem level_140 : Rows 140 288 0 0 12 := by
  have h := row_product level_4 level_35 (by decide) (by decide) (by decide)
  exact h
theorem level_141 : Rows 141 192 0 0 4 := by
  have h := row_product level_3 level_47 (by decide) (by decide) (by decide)
  exact h
theorem level_142 : Rows 142 216 0 0 4 := by
  have h := row_product level_2 level_71 (by decide) (by decide) (by decide)
  exact h
theorem level_143 : Rows 143 168 0 0 4 := by
  have h := row_product level_11 level_13 (by decide) (by decide) (by decide)
  exact h
theorem level_144 : Rows 144 288 0 0 24 := by
  have h := row_product level_16 level_9 (by decide) (by decide) (by decide)
  exact h
theorem level_145 : Rows 145 180 4 0 4 := by
  have h := row_product level_5 level_29 (by decide) (by decide) (by decide)
  exact h
theorem level_146 : Rows 146 222 2 0 4 := by
  have h := row_product level_2 level_73 (by decide) (by decide) (by decide)
  exact h
theorem level_147 : Rows 147 224 0 2 16 := by
  have h := row_product level_3 level_49 (by decide) (by decide) (by decide)
  exact h
theorem level_148 : Rows 148 228 0 0 6 := by
  have h := row_product level_4 level_37 (by decide) (by decide) (by decide)
  exact h
theorem level_149 : Rows 149 150 2 0 2 := row_power 149 1 (by norm_num) (by decide)
theorem level_150 : Rows 150 360 0 0 24 := by
  have h := row_product level_2 level_75 (by decide) (by decide) (by decide)
  exact h
theorem level_151 : Rows 151 152 0 2 2 := row_power 151 1 (by norm_num) (by decide)
theorem level_152 : Rows 152 240 0 0 8 := by
  have h := row_product level_8 level_19 (by decide) (by decide) (by decide)
  exact h
theorem level_153 : Rows 153 216 0 0 8 := by
  have h := row_product level_9 level_17 (by decide) (by decide) (by decide)
  exact h
theorem level_154 : Rows 154 288 0 0 8 := by
  have h := row_product level_2 level_77 (by decide) (by decide) (by decide)
  exact h
theorem level_155 : Rows 155 192 0 0 4 := by
  have h := row_product level_5 level_31 (by decide) (by decide) (by decide)
  exact h
theorem level_156 : Rows 156 336 0 0 12 := by
  have h := row_product level_4 level_39 (by decide) (by decide) (by decide)
  exact h
theorem level_157 : Rows 157 158 2 2 2 := row_power 157 1 (by norm_num) (by decide)
theorem level_158 : Rows 158 240 0 0 4 := by
  have h := row_product level_2 level_79 (by decide) (by decide) (by decide)
  exact h
theorem level_159 : Rows 159 216 0 0 4 := by
  have h := row_product level_3 level_53 (by decide) (by decide) (by decide)
  exact h
theorem level_160 : Rows 160 288 0 0 16 := by
  have h := row_product level_32 level_5 (by decide) (by decide) (by decide)
  exact h
theorem level_161 : Rows 161 192 0 0 4 := by
  have h := row_product level_7 level_23 (by decide) (by decide) (by decide)
  exact h
theorem level_162 : Rows 162 324 0 0 24 := by
  have h := row_product level_2 level_81 (by decide) (by decide) (by decide)
  exact h
theorem level_163 : Rows 163 164 0 2 2 := row_power 163 1 (by norm_num) (by decide)
theorem level_164 : Rows 164 252 0 0 6 := by
  have h := row_product level_4 level_41 (by decide) (by decide) (by decide)
  exact h
theorem level_165 : Rows 165 288 0 0 8 := by
  have h := row_product level_3 level_55 (by decide) (by decide) (by decide)
  exact h
theorem level_166 : Rows 166 252 0 0 4 := by
  have h := row_product level_2 level_83 (by decide) (by decide) (by decide)
  exact h
theorem level_167 : Rows 167 168 0 0 2 := row_power 167 1 (by norm_num) (by decide)
theorem level_168 : Rows 168 (3*128) 0 0 16 := by
  have h := row_product level_8 level_21 (by decide) (by decide) (by decide)
  exact h
theorem level_169 : Rows 169 182 2 2 14 := row_power 13 2 (by norm_num) (by decide)
theorem level_170 : Rows 170 324 4 0 8 := by
  have h := row_product level_2 level_85 (by decide) (by decide) (by decide)
  exact h
theorem level_171 : Rows 171 240 0 0 8 := by
  have h := row_product level_9 level_19 (by decide) (by decide) (by decide)
  exact h
theorem level_172 : Rows 172 264 0 0 6 := by
  have h := row_product level_4 level_43 (by decide) (by decide) (by decide)
  exact h
theorem level_173 : Rows 173 174 2 0 2 := row_power 173 1 (by norm_num) (by decide)
theorem level_174 : Rows 174 360 0 0 8 := by
  have h := row_product level_2 level_87 (by decide) (by decide) (by decide)
  exact h
theorem level_175 : Rows 175 240 0 0 12 := by
  have h := row_product level_25 level_7 (by decide) (by decide) (by decide)
  exact h
theorem level_176 : Rows 176 288 0 0 12 := by
  have h := row_product level_16 level_11 (by decide) (by decide) (by decide)
  exact h
theorem level_177 : Rows 177 240 0 0 4 := by
  have h := row_product level_3 level_59 (by decide) (by decide) (by decide)
  exact h
theorem level_178 : Rows 178 270 2 0 4 := by
  have h := row_product level_2 level_89 (by decide) (by decide) (by decide)
  exact h
theorem level_179 : Rows 179 180 0 0 2 := row_power 179 1 (by norm_num) (by decide)
theorem level_180 : Rows 180 432 0 0 24 := by
  have h := row_product level_4 level_45 (by decide) (by decide) (by decide)
  exact h
theorem level_181 : Rows 181 182 2 2 2 := row_power 181 1 (by norm_num) (by decide)
theorem level_182 : Rows 182 336 0 0 8 := by
  have h := row_product level_2 level_91 (by decide) (by decide) (by decide)
  exact h
theorem level_183 : Rows 183 248 0 2 4 := by
  have h := row_product level_3 level_61 (by decide) (by decide) (by decide)
  exact h
theorem level_184 : Rows 184 288 0 0 8 := by
  have h := row_product level_8 level_23 (by decide) (by decide) (by decide)
  exact h
theorem level_185 : Rows 185 228 4 0 4 := by
  have h := row_product level_5 level_37 (by decide) (by decide) (by decide)
  exact h
theorem level_186 : Rows 186 (3*128) 0 0 8 := by
  have h := row_product level_2 level_93 (by decide) (by decide) (by decide)
  exact h
theorem level_187 : Rows 187 216 0 0 4 := by
  have h := row_product level_11 level_17 (by decide) (by decide) (by decide)
  exact h
theorem level_188 : Rows 188 288 0 0 6 := by
  have h := row_product level_4 level_47 (by decide) (by decide) (by decide)
  exact h
theorem level_189 : Rows 189 288 0 0 12 := by
  have h := row_product level_27 level_7 (by decide) (by decide) (by decide)
  exact h
theorem level_190 : Rows 190 360 0 0 8 := by
  have h := row_product level_2 level_95 (by decide) (by decide) (by decide)
  exact h
theorem level_191 : Rows 191 192 0 0 2 := row_power 191 1 (by norm_num) (by decide)
theorem level_192 : Rows 192 (3*128) 0 0 24 := by
  have h := row_product level_64 level_3 (by decide) (by decide) (by decide)
  exact h
theorem level_193 : Rows 193 194 2 2 2 := row_power 193 1 (by norm_num) (by decide)
theorem level_194 : Rows 194 294 2 0 4 := by
  have h := row_product level_2 level_97 (by decide) (by decide) (by decide)
  exact h
theorem level_195 : Rows 195 336 0 0 8 := by
  have h := row_product level_3 level_65 (by decide) (by decide) (by decide)
  exact h

#print axioms level_101
#print axioms level_102
#print axioms level_103
#print axioms level_104
#print axioms level_105
#print axioms level_106
#print axioms level_107
#print axioms level_108
#print axioms level_109
#print axioms level_110
#print axioms level_111
#print axioms level_112
#print axioms level_113
#print axioms level_114
#print axioms level_115
#print axioms level_116
#print axioms level_117
#print axioms level_118
#print axioms level_119
#print axioms level_120
#print axioms level_121
#print axioms level_122
#print axioms level_123
#print axioms level_124
#print axioms level_125
#print axioms level_126
#print axioms level_127
#print axioms level_128
#print axioms level_129
#print axioms level_130
#print axioms level_131
#print axioms level_132
#print axioms level_133
#print axioms level_134
#print axioms level_135
#print axioms level_136
#print axioms level_137
#print axioms level_138
#print axioms level_139
#print axioms level_140
#print axioms level_141
#print axioms level_142
#print axioms level_143
#print axioms level_144
#print axioms level_145
#print axioms level_146
#print axioms level_147
#print axioms level_148
#print axioms level_149
#print axioms level_150
#print axioms level_151
#print axioms level_152
#print axioms level_153
#print axioms level_154
#print axioms level_155
#print axioms level_156
#print axioms level_157
#print axioms level_158
#print axioms level_159
#print axioms level_160
#print axioms level_161
#print axioms level_162
#print axioms level_163
#print axioms level_164
#print axioms level_165
#print axioms level_166
#print axioms level_167
#print axioms level_168
#print axioms level_169
#print axioms level_170
#print axioms level_171
#print axioms level_172
#print axioms level_173
#print axioms level_174
#print axioms level_175
#print axioms level_176
#print axioms level_177
#print axioms level_178
#print axioms level_179
#print axioms level_180
#print axioms level_181
#print axioms level_182
#print axioms level_183
#print axioms level_184
#print axioms level_185
#print axioms level_186
#print axioms level_187
#print axioms level_188
#print axioms level_189
#print axioms level_190
#print axioms level_191
#print axioms level_192
#print axioms level_193
#print axioms level_194
#print axioms level_195
end EffectiveModularCurvesAndIsogenies
