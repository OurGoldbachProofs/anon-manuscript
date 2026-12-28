import ErdosHajnalBlockadesAndSixVertexSystems.EhbCCover
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCLevel0
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCLevel1
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCLevel2
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCLevel3
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCLevel4
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit0
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit1
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit3
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit7
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit11
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit12
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit13
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit15
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit30
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit31
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit63
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit75
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit76
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit77
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit79
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit86
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit87
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit94
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit95
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit116
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit117
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit119
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit127
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit222
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit223
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit235
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit236
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit237
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit239
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit254
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit255
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit507
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit511
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCOrbit1023

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

theorem cover1 : Covers 1 table1 := by
  apply cover_induction cover_empty (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · exact row_sound column0_0

theorem cover2 : Covers 2 table2 := by
  apply cover_induction cover1 (by decide +kernel)
  intro x hx
  simp only [table1, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · exact row_sound column1_0

theorem cover3 : Covers 3 table3 := by
  apply cover_induction cover2 (by decide +kernel)
  intro x hx
  simp only [table2, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact row_sound column2_0
  · exact row_sound column2_1

theorem cover4 : Covers 4 table4 := by
  apply cover_induction cover3 (by decide +kernel)
  intro x hx
  simp only [table3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact row_sound column3_0
  · exact row_sound column3_1
  · exact row_sound column3_3
  · exact row_sound column3_7

theorem cover5 : Covers 5 table5 := by
  apply cover_induction cover4 (by decide +kernel)
  intro x hx
  simp only [table4, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_sound column4_0
  · exact row_sound column4_1
  · exact row_sound column4_3
  · exact row_sound column4_7
  · exact row_sound column4_11
  · exact row_sound column4_12
  · exact row_sound column4_13
  · exact row_sound column4_15
  · exact row_sound column4_30
  · exact row_sound column4_31
  · exact row_sound column4_63

theorem cover6 : Covers 6 table6 := by
  apply cover_induction cover5 (by decide +kernel)
  intro x hx
  simp only [table5, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_sound column5_0
  · exact row_sound column5_1
  · exact row_sound column5_3
  · exact row_sound column5_7
  · exact row_sound column5_11
  · exact row_sound column5_12
  · exact row_sound column5_13
  · exact row_sound column5_15
  · exact row_sound column5_30
  · exact row_sound column5_31
  · exact row_sound column5_63
  · exact row_sound column5_75
  · exact row_sound column5_76
  · exact row_sound column5_77
  · exact row_sound column5_79
  · exact row_sound column5_86
  · exact row_sound column5_87
  · exact row_sound column5_94
  · exact row_sound column5_95
  · exact row_sound column5_116
  · exact row_sound column5_117
  · exact row_sound column5_119
  · exact row_sound column5_127
  · exact row_sound column5_222
  · exact row_sound column5_223
  · exact row_sound column5_235
  · exact row_sound column5_236
  · exact row_sound column5_237
  · exact row_sound column5_239
  · exact row_sound column5_254
  · exact row_sound column5_255
  · exact row_sound column5_507
  · exact row_sound column5_511
  · exact row_sound column5_1023

end Ehb
