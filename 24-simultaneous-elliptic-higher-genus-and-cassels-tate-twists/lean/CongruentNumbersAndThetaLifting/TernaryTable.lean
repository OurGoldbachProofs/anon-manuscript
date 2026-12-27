module
public import CongruentNumbersAndThetaLifting.CongruentInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

theorem counts_1 : counts 1 = (2,2) := by decide +kernel
theorem counts_2 : counts 2 = (2,2) := by decide +kernel
theorem counts_3 : counts 3 = (4,4) := by decide +kernel
theorem counts_5 : counts 5 = (0,0) := by decide +kernel
theorem counts_6 : counts 6 = (0,0) := by decide +kernel
theorem counts_7 : counts 7 = (0,0) := by decide +kernel
theorem counts_10 : counts 10 = (4,4) := by decide +kernel
theorem counts_11 : counts 11 = (4,12) := by decide +kernel
theorem counts_13 : counts 13 = (0,0) := by decide +kernel
theorem counts_14 : counts 14 = (0,0) := by decide +kernel
theorem counts_15 : counts 15 = (0,0) := by decide +kernel
theorem counts_17 : counts 17 = (4,16) := by decide +kernel
theorem counts_19 : counts 19 = (4,12) := by decide +kernel
theorem counts_21 : counts 21 = (0,0) := by decide +kernel
theorem counts_22 : counts 22 = (0,0) := by decide +kernel
theorem counts_23 : counts 23 = (0,0) := by decide +kernel
theorem counts_26 : counts 26 = (4,12) := by decide +kernel
theorem counts_29 : counts 29 = (0,0) := by decide +kernel
theorem counts_30 : counts 30 = (0,0) := by decide +kernel
theorem counts_31 : counts 31 = (0,0) := by decide +kernel
theorem counts_33 : counts 33 = (12,16) := by decide +kernel
theorem counts_34 : counts 34 = (4,8) := by decide +kernel
theorem counts_35 : counts 35 = (8,24) := by decide +kernel
theorem counts_37 : counts 37 = (0,0) := by decide +kernel
theorem counts_38 : counts 38 = (0,0) := by decide +kernel
theorem counts_39 : counts 39 = (0,0) := by decide +kernel
theorem counts_41 : counts 41 = (16,32) := by decide +kernel
theorem counts_42 : counts 42 = (0,8) := by decide +kernel
theorem counts_43 : counts 43 = (12,12) := by decide +kernel
theorem counts_46 : counts 46 = (0,0) := by decide +kernel
theorem counts_47 : counts 47 = (0,0) := by decide +kernel
theorem counts_51 : counts 51 = (16,24) := by decide +kernel
theorem counts_53 : counts 53 = (0,0) := by decide +kernel
theorem counts_55 : counts 55 = (0,0) := by decide +kernel
theorem counts_57 : counts 57 = (12,16) := by decide +kernel
theorem counts_58 : counts 58 = (4,4) := by decide +kernel
theorem counts_59 : counts 59 = (20,36) := by decide +kernel
theorem counts_61 : counts 61 = (0,0) := by decide +kernel
theorem counts_62 : counts 62 = (0,0) := by decide +kernel
theorem counts_65 : counts 65 = (16,32) := by decide +kernel
theorem counts_66 : counts 66 = (4,16) := by decide +kernel
theorem counts_67 : counts 67 = (4,12) := by decide +kernel
theorem counts_69 : counts 69 = (0,0) := by decide +kernel
theorem counts_70 : counts 70 = (0,0) := by decide +kernel
theorem counts_71 : counts 71 = (0,0) := by decide +kernel
theorem counts_73 : counts 73 = (12,16) := by decide +kernel
theorem counts_74 : counts 74 = (12,20) := by decide +kernel
theorem counts_77 : counts 77 = (0,0) := by decide +kernel
theorem counts_78 : counts 78 = (0,0) := by decide +kernel
theorem counts_79 : counts 79 = (0,0) := by decide +kernel
theorem counts_82 : counts 82 = (8,8) := by decide +kernel
theorem counts_83 : counts 83 = (20,36) := by decide +kernel
theorem counts_85 : counts 85 = (0,0) := by decide +kernel
theorem counts_86 : counts 86 = (0,0) := by decide +kernel
theorem counts_87 : counts 87 = (0,0) := by decide +kernel
theorem counts_89 : counts 89 = (20,48) := by decide +kernel
theorem counts_91 : counts 91 = (8,24) := by decide +kernel
theorem counts_93 : counts 93 = (0,0) := by decide +kernel
theorem counts_94 : counts 94 = (0,0) := by decide +kernel
theorem counts_95 : counts 95 = (0,0) := by decide +kernel
theorem counts_97 : counts 97 = (4,16) := by decide +kernel
theorem counts_107 : counts 107 = (12,36) := by decide +kernel
theorem counts_115 : counts 115 = (8,24) := by decide +kernel
theorem counts_123 : counts 123 = (8,24) := by decide +kernel
theorem counts_131 : counts 131 = (36,60) := by decide +kernel
theorem counts_139 : counts 139 = (20,36) := by decide +kernel
theorem counts_155 : counts 155 = (32,48) := by decide +kernel
theorem counts_163 : counts 163 = (12,12) := by decide +kernel
theorem counts_179 : counts 179 = (28,60) := by decide +kernel
theorem counts_187 : counts 187 = (16,24) := by decide +kernel
theorem counts_195 : counts 195 = (16,48) := by decide +kernel
theorem counts_203 : counts 203 = (32,48) := by decide +kernel
theorem counts_211 : counts 211 = (20,36) := by decide +kernel
theorem counts_219 : counts 219 = (24,48) := by decide +kernel
theorem counts_157 : counts 157 = (0,0) := by decide +kernel

#print axioms counts_1
#print axioms counts_2
#print axioms counts_3
#print axioms counts_5
#print axioms counts_6
#print axioms counts_7
#print axioms counts_10
#print axioms counts_11
#print axioms counts_13
#print axioms counts_14
#print axioms counts_15
#print axioms counts_17
#print axioms counts_19
#print axioms counts_21
#print axioms counts_22
#print axioms counts_23
#print axioms counts_26
#print axioms counts_29
#print axioms counts_30
#print axioms counts_31
#print axioms counts_33
#print axioms counts_34
#print axioms counts_35
#print axioms counts_37
#print axioms counts_38
#print axioms counts_39
#print axioms counts_41
#print axioms counts_42
#print axioms counts_43
#print axioms counts_46
#print axioms counts_47
#print axioms counts_51
#print axioms counts_53
#print axioms counts_55
#print axioms counts_57
#print axioms counts_58
#print axioms counts_59
#print axioms counts_61
#print axioms counts_62
#print axioms counts_65
#print axioms counts_66
#print axioms counts_67
#print axioms counts_69
#print axioms counts_70
#print axioms counts_71
#print axioms counts_73
#print axioms counts_74
#print axioms counts_77
#print axioms counts_78
#print axioms counts_79
#print axioms counts_82
#print axioms counts_83
#print axioms counts_85
#print axioms counts_86
#print axioms counts_87
#print axioms counts_89
#print axioms counts_91
#print axioms counts_93
#print axioms counts_94
#print axioms counts_95
#print axioms counts_97
#print axioms counts_107
#print axioms counts_115
#print axioms counts_123
#print axioms counts_131
#print axioms counts_139
#print axioms counts_155
#print axioms counts_163
#print axioms counts_179
#print axioms counts_187
#print axioms counts_195
#print axioms counts_203
#print axioms counts_211
#print axioms counts_219
#print axioms counts_157

end CongruentNumbersAndThetaLifting
