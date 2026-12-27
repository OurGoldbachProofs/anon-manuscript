import TranscendentalK3AndEtaleBrauerObstructions.TkeBranch

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Pencil
variable {F : Type*} [Field F] [CharZero F] {r : F}

theorem simplifyOdd (h : r^2=2) :
    labels (3) r = ![0,1,1/2,r/4 + 1/2,1/2 - r/4] := by
  have e : (1+(3)+2*r)*(1+(3)-2*r) = 8 := by linear_combination -4*h
  have nz := mul_ne_zero_iff.mp (e.trans_ne (by norm_num))
  have a := nz.1
  have b := nz.2
  unfold labels
  have x : ((3)+2*r)/(1+(3)+2*r) = r/4 + 1/2 := by
    rw [div_eq_iff a]
    linear_combination -1/2*h
  have y : ((3)-2*r)/(1+(3)-2*r) = 1/2 - r/4 := by
    rw [div_eq_iff b]
    linear_combination -1/2*h
  rw [x,y]

theorem pairOdd01  :
    safe (0 : F) (1) := by
  norm_num [safe]

theorem pairOdd02  :
    safe (0 : F) (1/2) := by
  norm_num [safe]

theorem pairOdd03 (h : r^2=2) :
    safe (0 : F) (r/4 + 1/2) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (2*r - 4)*e + (1/2)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (280/1217 - 16*r/1217)*e + (r/1217 - 27/2434)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (67/4481 - 2*r/4481)*e + (4/4481)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (208/21607 - 5*r/21607)*e + (25/43214)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (149/22183 - 3*r/22183)*e + (9/22183)*h

theorem pairOdd04 (h : r^2=2) :
    safe (0 : F) (1/2 - r/4) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (-2*r - 4)*e + (1/2)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (16*r/1217 + 280/1217)*e + (-r/1217 - 27/2434)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (2*r/4481 + 67/4481)*e + (4/4481)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (5*r/21607 + 208/21607)*e + (25/43214)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (3*r/22183 + 149/22183)*e + (9/22183)*h

theorem pairOdd12  :
    safe (1 : F) (1/2) := by
  norm_num [safe]

theorem pairOdd13 (h : r^2=2) :
    safe (1 : F) (r/4 + 1/2) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (2*r + 4)*e + (1/2)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (16*r/1217 + 280/1217)*e + (-r/1217 - 27/2434)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (604/45521 - 18*r/45521)*e + (81/91042)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (916/104761 - 22*r/104761)*e + (121/209522)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (1292/208489 - 26*r/208489)*e + (169/416978)*h

theorem pairOdd14 (h : r^2=2) :
    safe (1 : F) (1/2 - r/4) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (4 - 2*r)*e + (1/2)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (280/1217 - 16*r/1217)*e + (r/1217 - 27/2434)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (18*r/45521 + 604/45521)*e + (81/91042)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (22*r/104761 + 916/104761)*e + (121/209522)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (26*r/208489 + 1292/208489)*e + (169/416978)*h

theorem pairOdd23 (h : r^2=2) :
    safe (1/2 : F) (r/4 + 1/2) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (-2*r)*e + (-1/2)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (8/33)*e + (-1/66)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (2280/162161 - 68*r/162161)*e + (289/324322)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (3496/381497 - 84*r/381497)*e + (441/762994)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (4968/770657 - 100*r/770657)*e + (625/1541314)*h

theorem pairOdd24 (h : r^2=2) :
    safe (1/2 : F) (1/2 - r/4) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (2*r)*e + (-1/2)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (8/33)*e + (-1/66)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (68*r/162161 + 2280/162161)*e + (289/324322)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (84*r/381497 + 3496/381497)*e + (441/762994)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (100*r/770657 + 4968/770657)*e + (625/1541314)*h

theorem pairOdd34 (h : r^2=2) :
    safe (r/4 + 1/2 : F) (1/2 - r/4) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (r)*e + (-1/2)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (2/9)*e + (-1/18)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (8/569)*e + (1/1138)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (8/873)*e + (1/1746)*h
  · intro e
    apply one_ne_zero (α := F)
    linear_combination (8/1241)*e + (1/2482)*h

set_option maxHeartbeats 1600000 in
theorem goodOdd (h : r^2=2) : Good (labels (3) r) := by
  rw [simplifyOdd h]
  intro i j ne
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · exact (pairOdd01 (F := F))
  · exact (pairOdd02 (F := F))
  · exact (pairOdd03 h)
  · exact (pairOdd04 h)
  · exact (pairOdd01 (F := F)).rev
  · exact (ne rfl).elim
  · exact (pairOdd12 (F := F))
  · exact (pairOdd13 h)
  · exact (pairOdd14 h)
  · exact (pairOdd02 (F := F)).rev
  · exact (pairOdd12 (F := F)).rev
  · exact (ne rfl).elim
  · exact (pairOdd23 h)
  · exact (pairOdd24 h)
  · exact (pairOdd03 h).rev
  · exact (pairOdd13 h).rev
  · exact (pairOdd23 h).rev
  · exact (ne rfl).elim
  · exact (pairOdd34 h)
  · exact (pairOdd04 h).rev
  · exact (pairOdd14 h).rev
  · exact (pairOdd24 h).rev
  · exact (pairOdd34 h).rev
  · exact (ne rfl).elim

end Pencil
end TranscendentalK3AndEtaleBrauerObstructions
