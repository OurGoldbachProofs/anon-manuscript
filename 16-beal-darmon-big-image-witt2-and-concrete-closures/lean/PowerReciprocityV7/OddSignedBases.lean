import PowerReciprocityV3.OddSymbols

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 35000

namespace SignedCoefficientGaps
open OddHilbert

def separates (p : ℕ) (a : ℤ) (q t : ℕ) (corrections raw : List ℕ) : Prop :=
  q.Prime ∧ (t^p : ℤ) ≡ a [ZMOD q] ∧
  ∃ e : Entry, e.q = q ∧ e.t = t ∧
    (∀ v, fieldLog p e v ↔ v = e.E) ∧
    ∀ v, fieldLog p e v → ∀ u ∈ corrections, (v + u) % p ∉ raw

theorem certify {p : ℕ} {a : ℤ} {e : Entry} {C R : List ℕ}
    (hp : p.Prime) (hq : e.q.Prime) (ht : (e.t^p : ℤ) ≡ a [ZMOD e.q])
    (hi : indicesOK p) (he : valid p (e.t^p%e.q) e)
    (hne : ∀ u ∈ C, (e.E+u)%p ∉ R) : separates p a e.q e.t C R := by
  have h := fieldLog_iff hp hi he hq
  refine ⟨hq, ht, e, rfl, rfl, h, ?_⟩
  intro v hv
  rw [(h v).mp hv]
  exact hne

theorem correction5_2_0 : ∀ v, fieldLog 5 ⟨2,0,4,0,0⟩ v ↔ v = 0 := by
  apply fieldLog_iff (A := 0)
  all_goals decide +kernel

theorem correction5_2_1 : ∀ v, fieldLog 5 ⟨2,1,4,4,1⟩ v ↔ v = 4 := by
  apply fieldLog_iff (A := 1)
  all_goals decide +kernel

theorem correction7_2_0 : ∀ v, fieldLog 7 ⟨2,0,3,0,0⟩ v ↔ v = 0 := by
  apply fieldLog_iff (A := 0)
  all_goals decide +kernel

theorem correction7_2_1 : ∀ v, fieldLog 7 ⟨2,1,3,1,1⟩ v ↔ v = 1 := by
  apply fieldLog_iff (A := 1)
  all_goals decide +kernel

theorem correction11_2_0 : ∀ v, fieldLog 11 ⟨2,0,10,0,0⟩ v ↔ v = 0 := by
  apply fieldLog_iff (A := 0)
  all_goals decide +kernel

theorem correction11_2_1 : ∀ v, fieldLog 11 ⟨2,1,10,8,1⟩ v ↔ v = 8 := by
  apply fieldLog_iff (A := 1)
  all_goals decide +kernel

theorem correction11_3_0 : ∀ v, fieldLog 11 ⟨3,0,5,0,0⟩ v ↔ v = 0 := by
  apply fieldLog_iff (A := 0)
  all_goals decide +kernel

theorem correction11_3_1 : ∀ v, fieldLog 11 ⟨3,1,5,0,1⟩ v ↔ v = 0 := by
  apply fieldLog_iff (A := 1)
  all_goals decide +kernel

theorem correction11_3_2 : ∀ v, fieldLog 11 ⟨3,2,5,0,0⟩ v ↔ v = 0 := by
  apply fieldLog_iff (A := 2)
  all_goals decide +kernel

theorem correction11_5_0 : ∀ v, fieldLog 11 ⟨5,0,5,0,0⟩ v ↔ v = 0 := by
  apply fieldLog_iff (A := 0)
  all_goals decide +kernel

theorem correction11_5_1 : ∀ v, fieldLog 11 ⟨5,1,5,9,4⟩ v ↔ v = 9 := by
  apply fieldLog_iff (A := 1)
  all_goals decide +kernel

theorem correction11_5_2 : ∀ v, fieldLog 11 ⟨5,2,5,0,0⟩ v ↔ v = 0 := by
  apply fieldLog_iff (A := 3)
  all_goals decide +kernel

theorem correction11_5_3 : ∀ v, fieldLog 11 ⟨5,3,5,7,0⟩ v ↔ v = 7 := by
  apply fieldLog_iff (A := 2)
  all_goals decide +kernel

theorem correction11_5_4 : ∀ v, fieldLog 11 ⟨5,4,5,9,0⟩ v ↔ v = 9 := by
  apply fieldLog_iff (A := 4)
  all_goals decide +kernel

theorem gap5Minus3 : separates 5 (-3) 7 2 [0, 1, 3] [0] := by
  apply certify (e := ⟨7,2,4,3,0⟩)
  all_goals decide +kernel

theorem gap7Minus3 : separates 7 (-3) 19 5 [0, 2, 4] [0] := by
  apply certify (e := ⟨19,5,6,6,0⟩)
  all_goals decide +kernel

theorem gap5Plus17 : separates 5 (17) 37 5 [0, 1, 2] [2] := by
  apply certify (e := ⟨37,5,4,4,0⟩)
  all_goals decide +kernel

theorem gap7Plus17 : separates 7 (17) 37 2 [0, 1, 4] [1] := by
  apply certify (e := ⟨37,2,3,6,0⟩)
  all_goals decide +kernel

theorem gap11Plus17 : separates 11 (17) 29 12 [0, 9, 10] [4] := by
  apply certify (e := ⟨29,12,10,7,0⟩)
  all_goals decide +kernel

theorem gap5Minus31 : separates 5 (-31) 67 10 [0] [0] := by
  apply certify (e := ⟨67,10,4,4,0⟩)
  all_goals decide +kernel

theorem gap11Minus31 : separates 11 (-31) 191 180 [0, 3, 7] [3] := by
  apply certify (e := ⟨191,180,5,9,0⟩)
  all_goals decide +kernel

theorem gap5Minus15 : separates 5 (-15) 19 16 [0, 1, 2] [0] := by
  apply certify (e := ⟨19,16,2,1,0⟩)
  all_goals decide +kernel

theorem gap7Minus15 : separates 7 (-15) 53 40 [0, 1, 4] [0] := by
  apply certify (e := ⟨53,40,3,1,0⟩)
  all_goals decide +kernel

theorem gap11Minus15 : separates 11 (-15) 139 69 [0, 9, 10] [1, 3] := by
  apply certify (e := ⟨139,69,10,7,0⟩)
  all_goals decide +kernel

theorem gap11Minus5 : separates 11 (-5) 17 11 [0, 5, 8] [8] := by
  apply certify (e := ⟨17,11,10,9,0⟩)
  all_goals decide +kernel

theorem gap11Plus11 : separates 11 (11) 241 203 [0, 1, 3, 4, 5, 6, 7, 8, 9] [0] := by
  apply certify (e := ⟨241,203,2,1,0⟩)
  all_goals decide +kernel

theorem gap11Plus13 : separates 11 (13) 79 40 [0, 5, 10] [3, 9] := by
  apply certify (e := ⟨79,40,10,6,0⟩)
  all_goals decide +kernel

#print axioms certify
#print axioms correction5_2_0
#print axioms correction5_2_1
#print axioms correction7_2_0
#print axioms correction7_2_1
#print axioms correction11_2_0
#print axioms correction11_2_1
#print axioms correction11_3_0
#print axioms correction11_3_1
#print axioms correction11_3_2
#print axioms correction11_5_0
#print axioms correction11_5_1
#print axioms correction11_5_2
#print axioms correction11_5_3
#print axioms correction11_5_4
#print axioms gap5Minus3
#print axioms gap7Minus3
#print axioms gap5Plus17
#print axioms gap7Plus17
#print axioms gap11Plus17
#print axioms gap5Minus31
#print axioms gap11Minus31
#print axioms gap5Minus15
#print axioms gap7Minus15
#print axioms gap11Minus15
#print axioms gap11Minus5
#print axioms gap11Plus11
#print axioms gap11Plus13
end SignedCoefficientGaps
