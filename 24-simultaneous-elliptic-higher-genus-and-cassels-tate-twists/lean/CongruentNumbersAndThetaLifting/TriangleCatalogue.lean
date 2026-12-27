module
public import CongruentNumbersAndThetaLifting.CongruentInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

theorem euclid_witness (n m k g : ℕ) (hg : 0 < g) (hk : 0 < k) (hm : k < m)
    (he : m*k*m^2 = n*g^2 + m*k*k^2) : Congruent n := by
  have hm' : (k:ℚ) < m := by exact_mod_cast hm
  have hk' : 0 < (k:ℚ) := by exact_mod_cast hk
  have hp : 0 < (m:ℚ) := hk'.trans hm'
  have he' : (m:ℚ)*k*m^2 = n*g^2 + (m:ℚ)*k*k^2 := by exact_mod_cast he
  refine ⟨⟨((m:ℚ)^2-k^2)/g,2*m*k/(g:ℚ),((m:ℚ)^2+k^2)/g,?_,?_,?_,?_,?_⟩⟩
  · exact div_pos (by nlinarith) (by positivity)
  · positivity
  · positivity
  · field_simp
    linear_combination he'
  · field_simp
    ring

theorem triangle_5 : Congruent 5 :=
  euclid_witness 5 5 4 6 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_6 : Congruent 6 :=
  euclid_witness 6 2 1 1 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_7 : Congruent 7 :=
  euclid_witness 7 16 9 60 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_13 : Congruent 13 :=
  euclid_witness 13 325 36 9690 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_14 : Congruent 14 :=
  euclid_witness 14 8 1 6 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_15 : Congruent 15 :=
  euclid_witness 15 4 1 2 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_21 : Congruent 21 :=
  euclid_witness 21 4 3 2 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_22 : Congruent 22 :=
  euclid_witness 22 50 49 105 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_23 : Congruent 23 :=
  euclid_witness 23 24336 17689 72306780 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_29 : Congruent 29 :=
  euclid_witness 29 4901 4900 90090 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_30 : Congruent 30 :=
  euclid_witness 30 3 2 1 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_31 : Congruent 31 :=
  euclid_witness 31 1600 81 103320 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_34 : Congruent 34 :=
  euclid_witness 34 9 8 6 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_37 : Congruent 37 :=
  euclid_witness 37 777925 1764 4737551070 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_38 : Congruent 38 :=
  euclid_witness 38 1250 289 118575 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_39 : Congruent 39 :=
  euclid_witness 39 13 12 10 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_41 : Congruent 41 :=
  euclid_witness 41 25 16 60 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_46 : Congruent 46 :=
  euclid_witness 46 72 49 462 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_47 : Congruent 47 :=
  euclid_witness 47 14561856 2289169 12111037689240 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_53 : Congruent 53 :=
  euclid_witness 53 1873180325 1158313156 297855654284978790 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_55 : Congruent 55 :=
  euclid_witness 55 125 44 1170 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_61 : Congruent 61 :=
  euclid_witness 61 12079525 10227204 9147755349330 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_62 : Congruent 62 :=
  euclid_witness 62 39200 22801 121068780 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_65 : Congruent 65 :=
  euclid_witness 65 9 4 6 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_69 : Congruent 69 :=
  euclid_witness 69 192 169 1976 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_70 : Congruent 70 :=
  euclid_witness 70 7 2 3 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_71 : Congruent 71 :=
  euclid_witness 71 3600 121 281820 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_77 : Congruent 77 :=
  euclid_witness 77 2816 2809 63600 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_78 : Congruent 78 :=
  euclid_witness 78 26 1 15 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_79 : Congruent 79 :=
  euclid_witness 79 169000000 166952241 495683115837000 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_85 : Congruent 85 :=
  euclid_witness 85 85 36 462 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_86 : Congruent 86 :=
  euclid_witness 86 338 49 4641 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_87 : Congruent 87 :=
  euclid_witness 87 17956 169 3353350 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_93 : Congruent 93 :=
  euclid_witness 93 1444 75 49210 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_94 : Congruent 94 :=
  euclid_witness 94 14112 529 3974124 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_95 : Congruent 95 :=
  euclid_witness 95 1445 76 49062 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_157 : Congruent 157 :=
  euclid_witness 157 443624018997429899709925 166136231668185267540804 8912332268928859588025535178967163570016480830 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_205 : Congruent 205 :=
  euclid_witness 205 45 4 42 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_219 : Congruent 219 :=
  euclid_witness 219 73 48 220 (by decide) (by decide) (by decide) (by decide +kernel)

theorem triangle_582 : Congruent 582 :=
  euclid_witness 582 194 169 715 (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms euclid_witness
#print axioms triangle_5
#print axioms triangle_6
#print axioms triangle_7
#print axioms triangle_13
#print axioms triangle_14
#print axioms triangle_15
#print axioms triangle_21
#print axioms triangle_22
#print axioms triangle_23
#print axioms triangle_29
#print axioms triangle_30
#print axioms triangle_31
#print axioms triangle_34
#print axioms triangle_37
#print axioms triangle_38
#print axioms triangle_39
#print axioms triangle_41
#print axioms triangle_46
#print axioms triangle_47
#print axioms triangle_53
#print axioms triangle_55
#print axioms triangle_61
#print axioms triangle_62
#print axioms triangle_65
#print axioms triangle_69
#print axioms triangle_70
#print axioms triangle_71
#print axioms triangle_77
#print axioms triangle_78
#print axioms triangle_79
#print axioms triangle_85
#print axioms triangle_86
#print axioms triangle_87
#print axioms triangle_93
#print axioms triangle_94
#print axioms triangle_95
#print axioms triangle_157
#print axioms triangle_205
#print axioms triangle_219
#print axioms triangle_582

end CongruentNumbersAndThetaLifting
