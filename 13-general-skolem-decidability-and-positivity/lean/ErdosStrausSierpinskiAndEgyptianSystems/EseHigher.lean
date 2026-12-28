module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseWheelSix
public import ErdosStrausSierpinskiAndEgyptianSystems.EseWheelSeven
public import ErdosStrausSierpinskiAndEgyptianSystems.EseSchinzel
public import ErdosStrausSierpinskiAndEgyptianSystems.EseSize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

theorem sixPrime :
    (∀ n, 2 ≤ n → Sol 6 n) ↔ ∀ p, Nat.Prime p → p % 420 ∈ leftSix → Sol 6 p := by
  rw [primeReduction]
  exact ⟨fun h p hp _ => h p hp,fun h p hp => (reduceSix hp.pos).elim id (h p hp)⟩

theorem sevenTwo : ¬Sol 7 2 := fun t => (by decide : ¬7 ≤ 3*2) t.size

theorem sevenOdd {p : ℕ} (hp : Nat.Prime p) (h : 3 ≤ p)
    (v : p % 210 ∈ leftSeven) : p % 210 = 1 := by
  have u : ¬2 ∣ p := fun d => (by omega : p ≠ 2) ((hp.dvd_iff_eq (by decide)).mp d)
  have e := Nat.mod_mod_of_dvd p (show 2 ∣ 210 by decide)
  simp only [leftSeven,List.mem_cons,List.not_mem_nil,or_false] at v
  omega

theorem sevenPrime :
    (∀ n, 3 ≤ n → Sol 7 n) ↔ ∀ p, Nat.Prime p → p % 210 = 1 → Sol 7 p := by
  constructor
  · intro h p hp a
    have := hp.two_le
    exact h p (by omega)
  intro h
  apply (finiteBridge (by decide : 2 ≤ 3)).mpr
  constructor
  · intro p hp h3
    exact (reduceSeven hp.pos).elim id (fun t => h p hp (sevenOdd hp h3 t))
  intro n hn u
  have a : Sol 7 3 := ⟨1,1,3,by unfold Triple; decide⟩
  have b : Sol 7 4 := ⟨1,2,4,by unfold Triple; decide⟩
  rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact ⟨1,3,15,by unfold Triple; decide⟩
  · exact a.scale (q:=2) (by decide)
  · exact ⟨2,3,6,by unfold Triple; decide⟩
  · exact b.scale (q:=2) (by decide)

end Ese
