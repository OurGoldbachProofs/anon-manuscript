module
public import EffectiveModularCurvesAndIsogenies.GenusCertificate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
theorem level_1 : Rows 1 1 1 1 1 := row_one
theorem level_2 : Rows 2 3 1 0 2 := row_power 2 1 (by norm_num) (by decide)
theorem level_3 : Rows 3 4 0 1 2 := row_power 3 1 (by norm_num) (by decide)
theorem level_4 : Rows 4 6 0 0 3 := row_power 2 2 (by norm_num) (by decide)
theorem level_5 : Rows 5 6 2 0 2 := row_power 5 1 (by norm_num) (by decide)
theorem level_6 : Rows 6 12 0 0 4 := by
  have h := row_product level_2 level_3 (by decide) (by decide) (by decide)
  exact h
theorem level_7 : Rows 7 8 0 2 2 := row_power 7 1 (by norm_num) (by decide)
theorem level_8 : Rows 8 12 0 0 4 := row_power 2 3 (by norm_num) (by decide)
theorem level_9 : Rows 9 12 0 0 4 := row_power 3 2 (by norm_num) (by decide)
theorem level_10 : Rows 10 18 2 0 4 := by
  have h := row_product level_2 level_5 (by decide) (by decide) (by decide)
  exact h
theorem level_11 : Rows 11 12 0 0 2 := row_power 11 1 (by norm_num) (by decide)
theorem level_12 : Rows 12 24 0 0 6 := by
  have h := row_product level_4 level_3 (by decide) (by decide) (by decide)
  exact h
theorem level_13 : Rows 13 14 2 2 2 := row_power 13 1 (by norm_num) (by decide)
theorem level_14 : Rows 14 24 0 0 4 := by
  have h := row_product level_2 level_7 (by decide) (by decide) (by decide)
  exact h
theorem level_15 : Rows 15 24 0 0 4 := by
  have h := row_product level_3 level_5 (by decide) (by decide) (by decide)
  exact h
theorem level_16 : Rows 16 24 0 0 6 := row_power 2 4 (by norm_num) (by decide)
theorem level_17 : Rows 17 18 2 0 2 := row_power 17 1 (by norm_num) (by decide)
theorem level_18 : Rows 18 36 0 0 8 := by
  have h := row_product level_2 level_9 (by decide) (by decide) (by decide)
  exact h
theorem level_19 : Rows 19 20 0 2 2 := row_power 19 1 (by norm_num) (by decide)
theorem level_20 : Rows 20 36 0 0 6 := by
  have h := row_product level_4 level_5 (by decide) (by decide) (by decide)
  exact h
theorem level_21 : Rows 21 32 0 2 4 := by
  have h := row_product level_3 level_7 (by decide) (by decide) (by decide)
  exact h
theorem level_22 : Rows 22 36 0 0 4 := by
  have h := row_product level_2 level_11 (by decide) (by decide) (by decide)
  exact h
theorem level_23 : Rows 23 24 0 0 2 := row_power 23 1 (by norm_num) (by decide)
theorem level_24 : Rows 24 48 0 0 8 := by
  have h := row_product level_8 level_3 (by decide) (by decide) (by decide)
  exact h
theorem level_25 : Rows 25 30 2 0 6 := row_power 5 2 (by norm_num) (by decide)
theorem level_26 : Rows 26 42 2 0 4 := by
  have h := row_product level_2 level_13 (by decide) (by decide) (by decide)
  exact h
theorem level_27 : Rows 27 36 0 0 6 := row_power 3 3 (by norm_num) (by decide)
theorem level_28 : Rows 28 48 0 0 6 := by
  have h := row_product level_4 level_7 (by decide) (by decide) (by decide)
  exact h
theorem level_29 : Rows 29 30 2 0 2 := row_power 29 1 (by norm_num) (by decide)
theorem level_30 : Rows 30 72 0 0 8 := by
  have h := row_product level_2 level_15 (by decide) (by decide) (by decide)
  exact h
theorem level_31 : Rows 31 32 0 2 2 := row_power 31 1 (by norm_num) (by decide)
theorem level_32 : Rows 32 48 0 0 8 := row_power 2 5 (by norm_num) (by decide)
theorem level_33 : Rows 33 48 0 0 4 := by
  have h := row_product level_3 level_11 (by decide) (by decide) (by decide)
  exact h
theorem level_34 : Rows 34 54 2 0 4 := by
  have h := row_product level_2 level_17 (by decide) (by decide) (by decide)
  exact h
theorem level_35 : Rows 35 48 0 0 4 := by
  have h := row_product level_5 level_7 (by decide) (by decide) (by decide)
  exact h
theorem level_36 : Rows 36 72 0 0 12 := by
  have h := row_product level_4 level_9 (by decide) (by decide) (by decide)
  exact h
theorem level_37 : Rows 37 38 2 2 2 := row_power 37 1 (by norm_num) (by decide)
theorem level_38 : Rows 38 60 0 0 4 := by
  have h := row_product level_2 level_19 (by decide) (by decide) (by decide)
  exact h
theorem level_39 : Rows 39 56 0 2 4 := by
  have h := row_product level_3 level_13 (by decide) (by decide) (by decide)
  exact h
theorem level_40 : Rows 40 72 0 0 8 := by
  have h := row_product level_8 level_5 (by decide) (by decide) (by decide)
  exact h
theorem level_41 : Rows 41 42 2 0 2 := row_power 41 1 (by norm_num) (by decide)
theorem level_42 : Rows 42 96 0 0 8 := by
  have h := row_product level_2 level_21 (by decide) (by decide) (by decide)
  exact h
theorem level_43 : Rows 43 44 0 2 2 := row_power 43 1 (by norm_num) (by decide)
theorem level_44 : Rows 44 72 0 0 6 := by
  have h := row_product level_4 level_11 (by decide) (by decide) (by decide)
  exact h
theorem level_45 : Rows 45 72 0 0 8 := by
  have h := row_product level_9 level_5 (by decide) (by decide) (by decide)
  exact h
theorem level_46 : Rows 46 72 0 0 4 := by
  have h := row_product level_2 level_23 (by decide) (by decide) (by decide)
  exact h
theorem level_47 : Rows 47 48 0 0 2 := row_power 47 1 (by norm_num) (by decide)
theorem level_48 : Rows 48 96 0 0 12 := by
  have h := row_product level_16 level_3 (by decide) (by decide) (by decide)
  exact h
theorem level_49 : Rows 49 56 0 2 8 := row_power 7 2 (by norm_num) (by decide)
theorem level_50 : Rows 50 90 2 0 12 := by
  have h := row_product level_2 level_25 (by decide) (by decide) (by decide)
  exact h
theorem level_51 : Rows 51 72 0 0 4 := by
  have h := row_product level_3 level_17 (by decide) (by decide) (by decide)
  exact h
theorem level_52 : Rows 52 84 0 0 6 := by
  have h := row_product level_4 level_13 (by decide) (by decide) (by decide)
  exact h
theorem level_53 : Rows 53 54 2 0 2 := row_power 53 1 (by norm_num) (by decide)
theorem level_54 : Rows 54 108 0 0 12 := by
  have h := row_product level_2 level_27 (by decide) (by decide) (by decide)
  exact h
theorem level_55 : Rows 55 72 0 0 4 := by
  have h := row_product level_5 level_11 (by decide) (by decide) (by decide)
  exact h
theorem level_56 : Rows 56 96 0 0 8 := by
  have h := row_product level_8 level_7 (by decide) (by decide) (by decide)
  exact h
theorem level_57 : Rows 57 80 0 2 4 := by
  have h := row_product level_3 level_19 (by decide) (by decide) (by decide)
  exact h
theorem level_58 : Rows 58 90 2 0 4 := by
  have h := row_product level_2 level_29 (by decide) (by decide) (by decide)
  exact h
theorem level_59 : Rows 59 60 0 0 2 := row_power 59 1 (by norm_num) (by decide)
theorem level_60 : Rows 60 144 0 0 12 := by
  have h := row_product level_4 level_15 (by decide) (by decide) (by decide)
  exact h
theorem level_61 : Rows 61 62 2 2 2 := row_power 61 1 (by norm_num) (by decide)
theorem level_62 : Rows 62 96 0 0 4 := by
  have h := row_product level_2 level_31 (by decide) (by decide) (by decide)
  exact h
theorem level_63 : Rows 63 96 0 0 8 := by
  have h := row_product level_9 level_7 (by decide) (by decide) (by decide)
  exact h
theorem level_64 : Rows 64 96 0 0 12 := row_power 2 6 (by norm_num) (by decide)
theorem level_65 : Rows 65 84 4 0 4 := by
  have h := row_product level_5 level_13 (by decide) (by decide) (by decide)
  exact h
theorem level_66 : Rows 66 144 0 0 8 := by
  have h := row_product level_2 level_33 (by decide) (by decide) (by decide)
  exact h
theorem level_67 : Rows 67 68 0 2 2 := row_power 67 1 (by norm_num) (by decide)
theorem level_68 : Rows 68 108 0 0 6 := by
  have h := row_product level_4 level_17 (by decide) (by decide) (by decide)
  exact h
theorem level_69 : Rows 69 96 0 0 4 := by
  have h := row_product level_3 level_23 (by decide) (by decide) (by decide)
  exact h
theorem level_70 : Rows 70 144 0 0 8 := by
  have h := row_product level_2 level_35 (by decide) (by decide) (by decide)
  exact h
theorem level_71 : Rows 71 72 0 0 2 := row_power 71 1 (by norm_num) (by decide)
theorem level_72 : Rows 72 144 0 0 16 := by
  have h := row_product level_8 level_9 (by decide) (by decide) (by decide)
  exact h
theorem level_73 : Rows 73 74 2 2 2 := row_power 73 1 (by norm_num) (by decide)
theorem level_74 : Rows 74 114 2 0 4 := by
  have h := row_product level_2 level_37 (by decide) (by decide) (by decide)
  exact h
theorem level_75 : Rows 75 120 0 0 12 := by
  have h := row_product level_3 level_25 (by decide) (by decide) (by decide)
  exact h
theorem level_76 : Rows 76 120 0 0 6 := by
  have h := row_product level_4 level_19 (by decide) (by decide) (by decide)
  exact h
theorem level_77 : Rows 77 96 0 0 4 := by
  have h := row_product level_7 level_11 (by decide) (by decide) (by decide)
  exact h
theorem level_78 : Rows 78 168 0 0 8 := by
  have h := row_product level_2 level_39 (by decide) (by decide) (by decide)
  exact h
theorem level_79 : Rows 79 80 0 2 2 := row_power 79 1 (by norm_num) (by decide)
theorem level_80 : Rows 80 144 0 0 12 := by
  have h := row_product level_16 level_5 (by decide) (by decide) (by decide)
  exact h
theorem level_81 : Rows 81 108 0 0 12 := row_power 3 4 (by norm_num) (by decide)
theorem level_82 : Rows 82 126 2 0 4 := by
  have h := row_product level_2 level_41 (by decide) (by decide) (by decide)
  exact h
theorem level_83 : Rows 83 84 0 0 2 := row_power 83 1 (by norm_num) (by decide)
theorem level_84 : Rows 84 192 0 0 12 := by
  have h := row_product level_4 level_21 (by decide) (by decide) (by decide)
  exact h
theorem level_85 : Rows 85 108 4 0 4 := by
  have h := row_product level_5 level_17 (by decide) (by decide) (by decide)
  exact h
theorem level_86 : Rows 86 132 0 0 4 := by
  have h := row_product level_2 level_43 (by decide) (by decide) (by decide)
  exact h
theorem level_87 : Rows 87 120 0 0 4 := by
  have h := row_product level_3 level_29 (by decide) (by decide) (by decide)
  exact h
theorem level_88 : Rows 88 144 0 0 8 := by
  have h := row_product level_8 level_11 (by decide) (by decide) (by decide)
  exact h
theorem level_89 : Rows 89 90 2 0 2 := row_power 89 1 (by norm_num) (by decide)
theorem level_90 : Rows 90 216 0 0 16 := by
  have h := row_product level_2 level_45 (by decide) (by decide) (by decide)
  exact h
theorem level_91 : Rows 91 112 0 4 4 := by
  have h := row_product level_7 level_13 (by decide) (by decide) (by decide)
  exact h
theorem level_92 : Rows 92 144 0 0 6 := by
  have h := row_product level_4 level_23 (by decide) (by decide) (by decide)
  exact h
theorem level_93 : Rows 93 128 0 2 4 := by
  have h := row_product level_3 level_31 (by decide) (by decide) (by decide)
  exact h
theorem level_94 : Rows 94 144 0 0 4 := by
  have h := row_product level_2 level_47 (by decide) (by decide) (by decide)
  exact h
theorem level_95 : Rows 95 120 0 0 4 := by
  have h := row_product level_5 level_19 (by decide) (by decide) (by decide)
  exact h
theorem level_96 : Rows 96 192 0 0 16 := by
  have h := row_product level_32 level_3 (by decide) (by decide) (by decide)
  exact h
theorem level_97 : Rows 97 98 2 2 2 := row_power 97 1 (by norm_num) (by decide)
theorem level_98 : Rows 98 168 0 0 16 := by
  have h := row_product level_2 level_49 (by decide) (by decide) (by decide)
  exact h
theorem level_99 : Rows 99 144 0 0 8 := by
  have h := row_product level_9 level_11 (by decide) (by decide) (by decide)
  exact h
theorem level_100 : Rows 100 180 0 0 18 := by
  have h := row_product level_4 level_25 (by decide) (by decide) (by decide)
  exact h

#print axioms level_1
#print axioms level_2
#print axioms level_3
#print axioms level_4
#print axioms level_5
#print axioms level_6
#print axioms level_7
#print axioms level_8
#print axioms level_9
#print axioms level_10
#print axioms level_11
#print axioms level_12
#print axioms level_13
#print axioms level_14
#print axioms level_15
#print axioms level_16
#print axioms level_17
#print axioms level_18
#print axioms level_19
#print axioms level_20
#print axioms level_21
#print axioms level_22
#print axioms level_23
#print axioms level_24
#print axioms level_25
#print axioms level_26
#print axioms level_27
#print axioms level_28
#print axioms level_29
#print axioms level_30
#print axioms level_31
#print axioms level_32
#print axioms level_33
#print axioms level_34
#print axioms level_35
#print axioms level_36
#print axioms level_37
#print axioms level_38
#print axioms level_39
#print axioms level_40
#print axioms level_41
#print axioms level_42
#print axioms level_43
#print axioms level_44
#print axioms level_45
#print axioms level_46
#print axioms level_47
#print axioms level_48
#print axioms level_49
#print axioms level_50
#print axioms level_51
#print axioms level_52
#print axioms level_53
#print axioms level_54
#print axioms level_55
#print axioms level_56
#print axioms level_57
#print axioms level_58
#print axioms level_59
#print axioms level_60
#print axioms level_61
#print axioms level_62
#print axioms level_63
#print axioms level_64
#print axioms level_65
#print axioms level_66
#print axioms level_67
#print axioms level_68
#print axioms level_69
#print axioms level_70
#print axioms level_71
#print axioms level_72
#print axioms level_73
#print axioms level_74
#print axioms level_75
#print axioms level_76
#print axioms level_77
#print axioms level_78
#print axioms level_79
#print axioms level_80
#print axioms level_81
#print axioms level_82
#print axioms level_83
#print axioms level_84
#print axioms level_85
#print axioms level_86
#print axioms level_87
#print axioms level_88
#print axioms level_89
#print axioms level_90
#print axioms level_91
#print axioms level_92
#print axioms level_93
#print axioms level_94
#print axioms level_95
#print axioms level_96
#print axioms level_97
#print axioms level_98
#print axioms level_99
#print axioms level_100
end EffectiveModularCurvesAndIsogenies
