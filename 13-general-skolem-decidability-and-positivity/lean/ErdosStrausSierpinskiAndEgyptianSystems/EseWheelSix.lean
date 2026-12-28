module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSalez

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Complete progression cover modulo 420 for numerator 6. -/

@[expose] public section

namespace Ese

def leftSix : List ℕ := [1, 181]

set_option maxHeartbeats 3000000 in
theorem wheelSix (r : Fin 420) :
    r.val % 2 = 0 ∨
    r.val % 3 = 0 ∨
    r.val % 6 = 5 ∨
    r.val % 12 = 7 ∨
    r.val % 5 = 0 ∨
    r.val % 5 = 4 ∨
    r.val % 30 = 7 ∨
    r.val % 30 = 13 ∨
    r.val % 7 = 0 ∨
    r.val % 35 = 11 ∨
    r.val % 35 = 16 ∨
    r.val % 84 = 73 ∨
    r.val % 84 = 61 ∨
    r.val ∈ leftSix := by
  revert r
  decide +kernel

theorem reduceSix {n : ℕ} (hn : 0 < n) :
    Sol 6 n ∨ n % 420 ∈ leftSix := by
  have t := wheelSix ⟨n % 420,Nat.mod_lt n (by decide)⟩
  simp only [Nat.mod_mod_of_dvd n (show 2 ∣ 420 by decide),
    Nat.mod_mod_of_dvd n (show 3 ∣ 420 by decide),
    Nat.mod_mod_of_dvd n (show 6 ∣ 420 by decide),
    Nat.mod_mod_of_dvd n (show 12 ∣ 420 by decide),
    Nat.mod_mod_of_dvd n (show 5 ∣ 420 by decide),
    Nat.mod_mod_of_dvd n (show 30 ∣ 420 by decide),
    Nat.mod_mod_of_dvd n (show 7 ∣ 420 by decide),
    Nat.mod_mod_of_dvd n (show 35 ∣ 420 by decide),
    Nat.mod_mod_of_dvd n (show 84 ∣ 420 by decide)] at t
  rcases t with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (byResidue hn (m:=2) (r:=0) (zeroRow ⟨1,1,1,by unfold Triple; decide⟩) h)
  · exact Or.inl (byResidue hn (m:=3) (r:=0) (zeroRow ⟨1,2,2,by unfold Triple; decide⟩) h)
  · exact Or.inl (byResidue hn (m:=6) (r:=5) (rowB 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=12) (r:=7) (rowF 2 1 5 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=5) (r:=0) (zeroRow ⟨1,6,30,by unfold Triple; decide⟩) h)
  · exact Or.inl (byResidue hn (m:=5) (r:=4) (rowA 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=30) (r:=7) (rowG 1 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=30) (r:=13) (rowG 1 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=7) (r:=0) (zeroRow ⟨2,3,42,by unfold Triple; decide⟩) h)
  · exact Or.inl (byResidue hn (m:=35) (r:=11) (rowA 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=35) (r:=16) (rowA 3 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=84) (r:=73) (rowF 14 1 11 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=84) (r:=61) (rowF 14 1 107 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inr h

theorem outsideSix {n : ℕ} (hn : 0 < n) (h : n % 420 ∉ leftSix) : Sol 6 n :=
  (reduceSix hn).resolve_right h

theorem checkSixCard : leftSix.length = 2 ∧ leftSix.Nodup := by decide

end Ese
