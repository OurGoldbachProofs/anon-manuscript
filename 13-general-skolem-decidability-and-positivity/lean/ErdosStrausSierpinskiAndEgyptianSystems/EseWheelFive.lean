module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSalez

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Complete progression cover modulo 1260 for numerator 5. -/

@[expose] public section

namespace Ese

def leftFive : List ℕ := [1]

set_option maxHeartbeats 3000000 in
theorem wheelFive (r : Fin 1260) :
    r.val % 2 = 0 ∨
    r.val % 4 = 3 ∨
    r.val % 3 = 0 ∨
    r.val % 5 = 0 ∨
    r.val % 5 = 4 ∨
    r.val % 5 = 3 ∨
    r.val % 5 = 2 ∨
    r.val % 15 = 11 ∨
    r.val % 9 = 4 ∨
    r.val % 9 = 7 ∨
    r.val % 7 = 0 ∨
    r.val % 14 = 13 ∨
    r.val % 14 = 9 ∨
    r.val % 14 = 11 ∨
    r.val % 35 = 31 ∨
    r.val % 35 = 26 ∨
    r.val ∈ leftFive := by
  revert r
  decide +kernel

theorem reduceFive {n : ℕ} (hn : 0 < n) :
    Sol 5 n ∨ n % 1260 ∈ leftFive := by
  have t := wheelFive ⟨n % 1260,Nat.mod_lt n (by decide)⟩
  simp only [Nat.mod_mod_of_dvd n (show 2 ∣ 1260 by decide),
    Nat.mod_mod_of_dvd n (show 4 ∣ 1260 by decide),
    Nat.mod_mod_of_dvd n (show 3 ∣ 1260 by decide),
    Nat.mod_mod_of_dvd n (show 5 ∣ 1260 by decide),
    Nat.mod_mod_of_dvd n (show 15 ∣ 1260 by decide),
    Nat.mod_mod_of_dvd n (show 9 ∣ 1260 by decide),
    Nat.mod_mod_of_dvd n (show 7 ∣ 1260 by decide),
    Nat.mod_mod_of_dvd n (show 14 ∣ 1260 by decide),
    Nat.mod_mod_of_dvd n (show 35 ∣ 1260 by decide)] at t
  rcases t with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (byResidue hn (m:=2) (r:=0) (zeroRow ⟨1,1,2,by unfold Triple; decide⟩) h)
  · exact Or.inl (byResidue hn (m:=4) (r:=3) (rowA 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=3) (r:=0) (zeroRow ⟨1,2,6,by unfold Triple; decide⟩) h)
  · exact Or.inl (byResidue hn (m:=5) (r:=0) (zeroRow ⟨2,3,6,by unfold Triple; decide⟩) h)
  · exact Or.inl (byResidue hn (m:=5) (r:=4) (rowB 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=5) (r:=3) (rowB 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=5) (r:=2) (rowD 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=15) (r:=11) (rowB 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=9) (r:=4) (rowA 1 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=9) (r:=7) (rowA 2 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=7) (r:=0) (zeroRow ⟨2,5,70,by unfold Triple; decide⟩) h)
  · exact Or.inl (byResidue hn (m:=14) (r:=13) (rowA 1 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=14) (r:=9) (rowA 1 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=14) (r:=11) (rowA 3 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=35) (r:=31) (rowB 1 7 4 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=35) (r:=26) (rowD 1 7 4 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inr h

theorem outsideFive {n : ℕ} (hn : 0 < n) (h : n % 1260 ∉ leftFive) : Sol 5 n :=
  (reduceFive hn).resolve_right h

theorem checkFiveCard : leftFive.length = 1 ∧ leftFive.Nodup := by decide

end Ese
