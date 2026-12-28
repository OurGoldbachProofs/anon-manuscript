module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSalez

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Complete progression cover modulo 840 for numerator 4. -/

@[expose] public section

namespace Ese

def leftFour : List ℕ := [1, 121, 169, 289, 361, 529]

set_option maxHeartbeats 3000000 in
theorem wheelFour (r : Fin 840) :
    r.val % 2 = 0 ∨
    r.val % 4 = 3 ∨
    r.val % 8 = 5 ∨
    r.val % 3 = 0 ∨
    r.val % 3 = 2 ∨
    r.val % 5 = 0 ∨
    r.val % 15 = 7 ∨
    r.val % 15 = 13 ∨
    r.val % 7 = 0 ∨
    r.val % 7 = 6 ∨
    r.val % 7 = 3 ∨
    r.val % 7 = 5 ∨
    r.val ∈ leftFour := by
  revert r
  decide +kernel

theorem reduceFour {n : ℕ} (hn : 0 < n) :
    Sol 4 n ∨ n % 840 ∈ leftFour := by
  have t := wheelFour ⟨n % 840,Nat.mod_lt n (by decide)⟩
  simp only [Nat.mod_mod_of_dvd n (show 2 ∣ 840 by decide),
    Nat.mod_mod_of_dvd n (show 4 ∣ 840 by decide),
    Nat.mod_mod_of_dvd n (show 8 ∣ 840 by decide),
    Nat.mod_mod_of_dvd n (show 3 ∣ 840 by decide),
    Nat.mod_mod_of_dvd n (show 5 ∣ 840 by decide),
    Nat.mod_mod_of_dvd n (show 15 ∣ 840 by decide),
    Nat.mod_mod_of_dvd n (show 7 ∣ 840 by decide)] at t
  rcases t with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (byResidue hn (m:=2) (r:=0) (zeroRow ⟨1,2,2,by unfold Triple; decide⟩) h)
  · exact Or.inl (byResidue hn (m:=4) (r:=3) (rowB 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=8) (r:=5) (rowB 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=3) (r:=0) (zeroRow ⟨1,4,12,by unfold Triple; decide⟩) h)
  · exact Or.inl (byResidue hn (m:=3) (r:=2) (rowA 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=5) (r:=0) (zeroRow ⟨2,4,20,by unfold Triple; decide⟩) h)
  · exact Or.inl (byResidue hn (m:=15) (r:=7) (rowA 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=15) (r:=13) (rowA 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=7) (r:=0) (zeroRow ⟨2,15,210,by unfold Triple; decide⟩) h)
  · exact Or.inl (byResidue hn (m:=7) (r:=6) (rowA 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=7) (r:=3) (rowA 1 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inl (byResidue hn (m:=7) (r:=5) (rowA 2 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)) h)
  · exact Or.inr h

theorem outsideFour {n : ℕ} (hn : 0 < n) (h : n % 840 ∉ leftFour) : Sol 4 n :=
  (reduceFour hn).resolve_right h

theorem checkFourCard : leftFour.length = 6 ∧ leftFour.Nodup := by decide

end Ese
