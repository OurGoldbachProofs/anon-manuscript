import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSymMass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

variable {V : Type}

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-- The finite, with-replacement identity has no correction term. -/
theorem sum_labels (t : Finset V) (g : Function5 V) :
    total t (labels g) = 120 * total t g := by
  have perm01243 : total t (fun x y z w u => g x y z u w) = total t g :=
    swap3 t g
  have perm01324 : total t (fun x y z w u => g x y w z u) = total t g :=
    swap2 t g
  have perm01342 : total t (fun x y z w u => g x y w u z) = total t g :=
    (swap2 t (fun x y z w u => g x y z u w)).trans perm01243
  have perm01423 : total t (fun x y z w u => g x y u z w) = total t g :=
    (swap3 t (fun x y z w u => g x y w z u)).trans perm01324
  have perm01432 : total t (fun x y z w u => g x y u w z) = total t g :=
    (swap2 t (fun x y z w u => g x y u z w)).trans perm01423
  have perm02134 : total t (fun x y z w u => g x z y w u) = total t g :=
    swap1 t g
  have perm02143 : total t (fun x y z w u => g x z y u w) = total t g :=
    (swap1 t (fun x y z w u => g x y z u w)).trans perm01243
  have perm02314 : total t (fun x y z w u => g x z w y u) = total t g :=
    (swap1 t (fun x y z w u => g x y w z u)).trans perm01324
  have perm02341 : total t (fun x y z w u => g x z w u y) = total t g :=
    (swap1 t (fun x y z w u => g x y w u z)).trans perm01342
  have perm02413 : total t (fun x y z w u => g x z u y w) = total t g :=
    (swap1 t (fun x y z w u => g x y u z w)).trans perm01423
  have perm02431 : total t (fun x y z w u => g x z u w y) = total t g :=
    (swap1 t (fun x y z w u => g x y u w z)).trans perm01432
  have perm03124 : total t (fun x y z w u => g x w y z u) = total t g :=
    (swap2 t (fun x y z w u => g x z y w u)).trans perm02134
  have perm03142 : total t (fun x y z w u => g x w y u z) = total t g :=
    (swap2 t (fun x y z w u => g x z y u w)).trans perm02143
  have perm03214 : total t (fun x y z w u => g x w z y u) = total t g :=
    (swap1 t (fun x y z w u => g x w y z u)).trans perm03124
  have perm03241 : total t (fun x y z w u => g x w z u y) = total t g :=
    (swap1 t (fun x y z w u => g x w y u z)).trans perm03142
  have perm03412 : total t (fun x y z w u => g x w u y z) = total t g :=
    (swap2 t (fun x y z w u => g x z u y w)).trans perm02413
  have perm03421 : total t (fun x y z w u => g x w u z y) = total t g :=
    (swap1 t (fun x y z w u => g x w u y z)).trans perm03412
  have perm04123 : total t (fun x y z w u => g x u y z w) = total t g :=
    (swap3 t (fun x y z w u => g x w y z u)).trans perm03124
  have perm04132 : total t (fun x y z w u => g x u y w z) = total t g :=
    (swap2 t (fun x y z w u => g x u y z w)).trans perm04123
  have perm04213 : total t (fun x y z w u => g x u z y w) = total t g :=
    (swap1 t (fun x y z w u => g x u y z w)).trans perm04123
  have perm04231 : total t (fun x y z w u => g x u z w y) = total t g :=
    (swap1 t (fun x y z w u => g x u y w z)).trans perm04132
  have perm04312 : total t (fun x y z w u => g x u w y z) = total t g :=
    (swap2 t (fun x y z w u => g x u z y w)).trans perm04213
  have perm04321 : total t (fun x y z w u => g x u w z y) = total t g :=
    (swap1 t (fun x y z w u => g x u w y z)).trans perm04312
  have perm10234 : total t (fun x y z w u => g y x z w u) = total t g :=
    swap0 t g
  have perm10243 : total t (fun x y z w u => g y x z u w) = total t g :=
    (swap0 t (fun x y z w u => g x y z u w)).trans perm01243
  have perm10324 : total t (fun x y z w u => g y x w z u) = total t g :=
    (swap0 t (fun x y z w u => g x y w z u)).trans perm01324
  have perm10342 : total t (fun x y z w u => g y x w u z) = total t g :=
    (swap0 t (fun x y z w u => g x y w u z)).trans perm01342
  have perm10423 : total t (fun x y z w u => g y x u z w) = total t g :=
    (swap0 t (fun x y z w u => g x y u z w)).trans perm01423
  have perm10432 : total t (fun x y z w u => g y x u w z) = total t g :=
    (swap0 t (fun x y z w u => g x y u w z)).trans perm01432
  have perm12034 : total t (fun x y z w u => g y z x w u) = total t g :=
    (swap0 t (fun x y z w u => g x z y w u)).trans perm02134
  have perm12043 : total t (fun x y z w u => g y z x u w) = total t g :=
    (swap0 t (fun x y z w u => g x z y u w)).trans perm02143
  have perm12304 : total t (fun x y z w u => g y z w x u) = total t g :=
    (swap0 t (fun x y z w u => g x z w y u)).trans perm02314
  have perm12340 : total t (fun x y z w u => g y z w u x) = total t g :=
    (swap0 t (fun x y z w u => g x z w u y)).trans perm02341
  have perm12403 : total t (fun x y z w u => g y z u x w) = total t g :=
    (swap0 t (fun x y z w u => g x z u y w)).trans perm02413
  have perm12430 : total t (fun x y z w u => g y z u w x) = total t g :=
    (swap0 t (fun x y z w u => g x z u w y)).trans perm02431
  have perm13024 : total t (fun x y z w u => g y w x z u) = total t g :=
    (swap0 t (fun x y z w u => g x w y z u)).trans perm03124
  have perm13042 : total t (fun x y z w u => g y w x u z) = total t g :=
    (swap0 t (fun x y z w u => g x w y u z)).trans perm03142
  have perm13204 : total t (fun x y z w u => g y w z x u) = total t g :=
    (swap0 t (fun x y z w u => g x w z y u)).trans perm03214
  have perm13240 : total t (fun x y z w u => g y w z u x) = total t g :=
    (swap0 t (fun x y z w u => g x w z u y)).trans perm03241
  have perm13402 : total t (fun x y z w u => g y w u x z) = total t g :=
    (swap0 t (fun x y z w u => g x w u y z)).trans perm03412
  have perm13420 : total t (fun x y z w u => g y w u z x) = total t g :=
    (swap0 t (fun x y z w u => g x w u z y)).trans perm03421
  have perm14023 : total t (fun x y z w u => g y u x z w) = total t g :=
    (swap0 t (fun x y z w u => g x u y z w)).trans perm04123
  have perm14032 : total t (fun x y z w u => g y u x w z) = total t g :=
    (swap0 t (fun x y z w u => g x u y w z)).trans perm04132
  have perm14203 : total t (fun x y z w u => g y u z x w) = total t g :=
    (swap0 t (fun x y z w u => g x u z y w)).trans perm04213
  have perm14230 : total t (fun x y z w u => g y u z w x) = total t g :=
    (swap0 t (fun x y z w u => g x u z w y)).trans perm04231
  have perm14302 : total t (fun x y z w u => g y u w x z) = total t g :=
    (swap0 t (fun x y z w u => g x u w y z)).trans perm04312
  have perm14320 : total t (fun x y z w u => g y u w z x) = total t g :=
    (swap0 t (fun x y z w u => g x u w z y)).trans perm04321
  have perm20134 : total t (fun x y z w u => g z x y w u) = total t g :=
    (swap1 t (fun x y z w u => g y x z w u)).trans perm10234
  have perm20143 : total t (fun x y z w u => g z x y u w) = total t g :=
    (swap1 t (fun x y z w u => g y x z u w)).trans perm10243
  have perm20314 : total t (fun x y z w u => g z x w y u) = total t g :=
    (swap1 t (fun x y z w u => g y x w z u)).trans perm10324
  have perm20341 : total t (fun x y z w u => g z x w u y) = total t g :=
    (swap1 t (fun x y z w u => g y x w u z)).trans perm10342
  have perm20413 : total t (fun x y z w u => g z x u y w) = total t g :=
    (swap1 t (fun x y z w u => g y x u z w)).trans perm10423
  have perm20431 : total t (fun x y z w u => g z x u w y) = total t g :=
    (swap1 t (fun x y z w u => g y x u w z)).trans perm10432
  have perm21034 : total t (fun x y z w u => g z y x w u) = total t g :=
    (swap0 t (fun x y z w u => g z x y w u)).trans perm20134
  have perm21043 : total t (fun x y z w u => g z y x u w) = total t g :=
    (swap0 t (fun x y z w u => g z x y u w)).trans perm20143
  have perm21304 : total t (fun x y z w u => g z y w x u) = total t g :=
    (swap0 t (fun x y z w u => g z x w y u)).trans perm20314
  have perm21340 : total t (fun x y z w u => g z y w u x) = total t g :=
    (swap0 t (fun x y z w u => g z x w u y)).trans perm20341
  have perm21403 : total t (fun x y z w u => g z y u x w) = total t g :=
    (swap0 t (fun x y z w u => g z x u y w)).trans perm20413
  have perm21430 : total t (fun x y z w u => g z y u w x) = total t g :=
    (swap0 t (fun x y z w u => g z x u w y)).trans perm20431
  have perm23014 : total t (fun x y z w u => g z w x y u) = total t g :=
    (swap1 t (fun x y z w u => g y w x z u)).trans perm13024
  have perm23041 : total t (fun x y z w u => g z w x u y) = total t g :=
    (swap1 t (fun x y z w u => g y w x u z)).trans perm13042
  have perm23104 : total t (fun x y z w u => g z w y x u) = total t g :=
    (swap0 t (fun x y z w u => g z w x y u)).trans perm23014
  have perm23140 : total t (fun x y z w u => g z w y u x) = total t g :=
    (swap0 t (fun x y z w u => g z w x u y)).trans perm23041
  have perm23401 : total t (fun x y z w u => g z w u x y) = total t g :=
    (swap1 t (fun x y z w u => g y w u x z)).trans perm13402
  have perm23410 : total t (fun x y z w u => g z w u y x) = total t g :=
    (swap0 t (fun x y z w u => g z w u x y)).trans perm23401
  have perm24013 : total t (fun x y z w u => g z u x y w) = total t g :=
    (swap1 t (fun x y z w u => g y u x z w)).trans perm14023
  have perm24031 : total t (fun x y z w u => g z u x w y) = total t g :=
    (swap1 t (fun x y z w u => g y u x w z)).trans perm14032
  have perm24103 : total t (fun x y z w u => g z u y x w) = total t g :=
    (swap0 t (fun x y z w u => g z u x y w)).trans perm24013
  have perm24130 : total t (fun x y z w u => g z u y w x) = total t g :=
    (swap0 t (fun x y z w u => g z u x w y)).trans perm24031
  have perm24301 : total t (fun x y z w u => g z u w x y) = total t g :=
    (swap1 t (fun x y z w u => g y u w x z)).trans perm14302
  have perm24310 : total t (fun x y z w u => g z u w y x) = total t g :=
    (swap0 t (fun x y z w u => g z u w x y)).trans perm24301
  have perm30124 : total t (fun x y z w u => g w x y z u) = total t g :=
    (swap2 t (fun x y z w u => g z x y w u)).trans perm20134
  have perm30142 : total t (fun x y z w u => g w x y u z) = total t g :=
    (swap2 t (fun x y z w u => g z x y u w)).trans perm20143
  have perm30214 : total t (fun x y z w u => g w x z y u) = total t g :=
    (swap1 t (fun x y z w u => g w x y z u)).trans perm30124
  have perm30241 : total t (fun x y z w u => g w x z u y) = total t g :=
    (swap1 t (fun x y z w u => g w x y u z)).trans perm30142
  have perm30412 : total t (fun x y z w u => g w x u y z) = total t g :=
    (swap2 t (fun x y z w u => g z x u y w)).trans perm20413
  have perm30421 : total t (fun x y z w u => g w x u z y) = total t g :=
    (swap1 t (fun x y z w u => g w x u y z)).trans perm30412
  have perm31024 : total t (fun x y z w u => g w y x z u) = total t g :=
    (swap0 t (fun x y z w u => g w x y z u)).trans perm30124
  have perm31042 : total t (fun x y z w u => g w y x u z) = total t g :=
    (swap0 t (fun x y z w u => g w x y u z)).trans perm30142
  have perm31204 : total t (fun x y z w u => g w y z x u) = total t g :=
    (swap0 t (fun x y z w u => g w x z y u)).trans perm30214
  have perm31240 : total t (fun x y z w u => g w y z u x) = total t g :=
    (swap0 t (fun x y z w u => g w x z u y)).trans perm30241
  have perm31402 : total t (fun x y z w u => g w y u x z) = total t g :=
    (swap0 t (fun x y z w u => g w x u y z)).trans perm30412
  have perm31420 : total t (fun x y z w u => g w y u z x) = total t g :=
    (swap0 t (fun x y z w u => g w x u z y)).trans perm30421
  have perm32014 : total t (fun x y z w u => g w z x y u) = total t g :=
    (swap1 t (fun x y z w u => g w y x z u)).trans perm31024
  have perm32041 : total t (fun x y z w u => g w z x u y) = total t g :=
    (swap1 t (fun x y z w u => g w y x u z)).trans perm31042
  have perm32104 : total t (fun x y z w u => g w z y x u) = total t g :=
    (swap0 t (fun x y z w u => g w z x y u)).trans perm32014
  have perm32140 : total t (fun x y z w u => g w z y u x) = total t g :=
    (swap0 t (fun x y z w u => g w z x u y)).trans perm32041
  have perm32401 : total t (fun x y z w u => g w z u x y) = total t g :=
    (swap1 t (fun x y z w u => g w y u x z)).trans perm31402
  have perm32410 : total t (fun x y z w u => g w z u y x) = total t g :=
    (swap0 t (fun x y z w u => g w z u x y)).trans perm32401
  have perm34012 : total t (fun x y z w u => g w u x y z) = total t g :=
    (swap2 t (fun x y z w u => g z u x y w)).trans perm24013
  have perm34021 : total t (fun x y z w u => g w u x z y) = total t g :=
    (swap1 t (fun x y z w u => g w u x y z)).trans perm34012
  have perm34102 : total t (fun x y z w u => g w u y x z) = total t g :=
    (swap0 t (fun x y z w u => g w u x y z)).trans perm34012
  have perm34120 : total t (fun x y z w u => g w u y z x) = total t g :=
    (swap0 t (fun x y z w u => g w u x z y)).trans perm34021
  have perm34201 : total t (fun x y z w u => g w u z x y) = total t g :=
    (swap1 t (fun x y z w u => g w u y x z)).trans perm34102
  have perm34210 : total t (fun x y z w u => g w u z y x) = total t g :=
    (swap0 t (fun x y z w u => g w u z x y)).trans perm34201
  have perm40123 : total t (fun x y z w u => g u x y z w) = total t g :=
    (swap3 t (fun x y z w u => g w x y z u)).trans perm30124
  have perm40132 : total t (fun x y z w u => g u x y w z) = total t g :=
    (swap2 t (fun x y z w u => g u x y z w)).trans perm40123
  have perm40213 : total t (fun x y z w u => g u x z y w) = total t g :=
    (swap1 t (fun x y z w u => g u x y z w)).trans perm40123
  have perm40231 : total t (fun x y z w u => g u x z w y) = total t g :=
    (swap1 t (fun x y z w u => g u x y w z)).trans perm40132
  have perm40312 : total t (fun x y z w u => g u x w y z) = total t g :=
    (swap2 t (fun x y z w u => g u x z y w)).trans perm40213
  have perm40321 : total t (fun x y z w u => g u x w z y) = total t g :=
    (swap1 t (fun x y z w u => g u x w y z)).trans perm40312
  have perm41023 : total t (fun x y z w u => g u y x z w) = total t g :=
    (swap0 t (fun x y z w u => g u x y z w)).trans perm40123
  have perm41032 : total t (fun x y z w u => g u y x w z) = total t g :=
    (swap0 t (fun x y z w u => g u x y w z)).trans perm40132
  have perm41203 : total t (fun x y z w u => g u y z x w) = total t g :=
    (swap0 t (fun x y z w u => g u x z y w)).trans perm40213
  have perm41230 : total t (fun x y z w u => g u y z w x) = total t g :=
    (swap0 t (fun x y z w u => g u x z w y)).trans perm40231
  have perm41302 : total t (fun x y z w u => g u y w x z) = total t g :=
    (swap0 t (fun x y z w u => g u x w y z)).trans perm40312
  have perm41320 : total t (fun x y z w u => g u y w z x) = total t g :=
    (swap0 t (fun x y z w u => g u x w z y)).trans perm40321
  have perm42013 : total t (fun x y z w u => g u z x y w) = total t g :=
    (swap1 t (fun x y z w u => g u y x z w)).trans perm41023
  have perm42031 : total t (fun x y z w u => g u z x w y) = total t g :=
    (swap1 t (fun x y z w u => g u y x w z)).trans perm41032
  have perm42103 : total t (fun x y z w u => g u z y x w) = total t g :=
    (swap0 t (fun x y z w u => g u z x y w)).trans perm42013
  have perm42130 : total t (fun x y z w u => g u z y w x) = total t g :=
    (swap0 t (fun x y z w u => g u z x w y)).trans perm42031
  have perm42301 : total t (fun x y z w u => g u z w x y) = total t g :=
    (swap1 t (fun x y z w u => g u y w x z)).trans perm41302
  have perm42310 : total t (fun x y z w u => g u z w y x) = total t g :=
    (swap0 t (fun x y z w u => g u z w x y)).trans perm42301
  have perm43012 : total t (fun x y z w u => g u w x y z) = total t g :=
    (swap2 t (fun x y z w u => g u z x y w)).trans perm42013
  have perm43021 : total t (fun x y z w u => g u w x z y) = total t g :=
    (swap1 t (fun x y z w u => g u w x y z)).trans perm43012
  have perm43102 : total t (fun x y z w u => g u w y x z) = total t g :=
    (swap0 t (fun x y z w u => g u w x y z)).trans perm43012
  have perm43120 : total t (fun x y z w u => g u w y z x) = total t g :=
    (swap0 t (fun x y z w u => g u w x z y)).trans perm43021
  have perm43201 : total t (fun x y z w u => g u w z x y) = total t g :=
    (swap1 t (fun x y z w u => g u w y x z)).trans perm43102
  have perm43210 : total t (fun x y z w u => g u w z y x) = total t g :=
    (swap0 t (fun x y z w u => g u w z x y)).trans perm43201
  unfold labels
  simp only [total_add,
    perm01243, perm01324, perm01342, perm01423, perm01432, perm02134,
    perm02143, perm02314, perm02341, perm02413, perm02431, perm03124,
    perm03142, perm03214, perm03241, perm03412, perm03421, perm04123,
    perm04132, perm04213, perm04231, perm04312, perm04321, perm10234,
    perm10243, perm10324, perm10342, perm10423, perm10432, perm12034,
    perm12043, perm12304, perm12340, perm12403, perm12430, perm13024,
    perm13042, perm13204, perm13240, perm13402, perm13420, perm14023,
    perm14032, perm14203, perm14230, perm14302, perm14320, perm20134,
    perm20143, perm20314, perm20341, perm20413, perm20431, perm21034,
    perm21043, perm21304, perm21340, perm21403, perm21430, perm23014,
    perm23041, perm23104, perm23140, perm23401, perm23410, perm24013,
    perm24031, perm24103, perm24130, perm24301, perm24310, perm30124,
    perm30142, perm30214, perm30241, perm30412, perm30421, perm31024,
    perm31042, perm31204, perm31240, perm31402, perm31420, perm32014,
    perm32041, perm32104, perm32140, perm32401, perm32410, perm34012,
    perm34021, perm34102, perm34120, perm34201, perm34210, perm40123,
    perm40132, perm40213, perm40231, perm40312, perm40321, perm41023,
    perm41032, perm41203, perm41230, perm41302, perm41320, perm42013,
    perm42031, perm42103, perm42130, perm42301, perm42310, perm43012,
    perm43021, perm43102, perm43120, perm43201, perm43210]
  ring

end Chc.Five
