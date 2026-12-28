module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSalez

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Complete progression cover modulo 210 for numerator 7. -/

@[expose] public section

namespace Ese

def leftSeven : List ℕ := [1, 2, 4, 8, 16, 22, 46, 86, 88, 92, 106, 148, 176]

set_option maxHeartbeats 3000000 in
theorem wheelSeven (r : Fin 210) :
    r.val % 3 = 0 ∨
    r.val % 6 = 5 ∨
    r.val % 5 = 0 ∨
    r.val % 7 = 0 ∨
    r.val % 7 = 6 ∨
    r.val % 7 = 5 ∨
    r.val % 7 = 3 ∨
    r.val % 14 = 11 ∨
    r.val % 14 = 9 ∨
    r.val % 21 = 11 ∨
    r.val % 35 = 29 ∨
    r.val % 35 = 23 ∨
    r.val % 35 = 9 ∨
    r.val % 35 = 32 ∨
    r.val % 70 = 57 ∨
    r.val % 70 = 43 ∨
    r.val % 105 = 37 ∨
    r.val ∈ leftSeven := by
  revert r
  decide +kernel

theorem reduceSeven {n : ℕ} (hn : 0 < n) :
    Sol 7 n ∨ n % 210 ∈ leftSeven := by
  have t := wheelSeven ⟨n % 210,Nat.mod_lt n (by decide)⟩
  simp only [Nat.mod_mod_of_dvd n (show 3 ∣ 210 by decide),
    Nat.mod_mod_of_dvd n (show 6 ∣ 210 by decide),
    Nat.mod_mod_of_dvd n (show 5 ∣ 210 by decide),
    Nat.mod_mod_of_dvd n (show 7 ∣ 210 by decide),
    Nat.mod_mod_of_dvd n (show 14 ∣ 210 by decide),
    Nat.mod_mod_of_dvd n (show 21 ∣ 210 by decide),
    Nat.mod_mod_of_dvd n (show 35 ∣ 210 by decide),
    Nat.mod_mod_of_dvd n (show 70 ∣ 210 by decide),
    Nat.mod_mod_of_dvd n (show 105 ∣ 210 by decide)] at t
  rcases t with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (byResidue hn (m:=3) (r:=0) (zeroRow ⟨1,1,3,by unfold Triple; decide⟩) h)
  · exact Or.inl (byResidue hn (m:=6) (r:=5) (rowA 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=5) (r:=0) (zeroRow ⟨1,3,15,by unfold Triple; decide⟩) h)
  · exact Or.inl (byResidue hn (m:=7) (r:=0) (zeroRow ⟨2,3,6,by unfold Triple; decide⟩) h)
  · exact Or.inl (byResidue hn (m:=7) (r:=6) (rowB 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=7) (r:=5) (rowB 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=7) (r:=3) (rowD 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=14) (r:=11) (rowB 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=14) (r:=9) (rowD 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=21) (r:=11) (rowC 1 1 3 (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=35) (r:=29) (rowB 1 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=35) (r:=23) (rowD 1 5 3 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=35) (r:=9) (rowE 1 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=35) (r:=32) (rowB 1 5 3 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=70) (r:=57) (rowF 5 2 13 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=70) (r:=43) (rowF 5 2 27 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=105) (r:=37) (rowE 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inr h

theorem outsideSeven {n : ℕ} (hn : 0 < n) (h : n % 210 ∉ leftSeven) : Sol 7 n :=
  (reduceSeven hn).resolve_right h

theorem checkSevenCard : leftSeven.length = 13 ∧ leftSeven.Nodup := by decide

end Ese
