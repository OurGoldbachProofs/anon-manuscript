import Init

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

namespace MixedDegreeSieve

def residues (m k : Nat) :=
  ((List.range m).map fun i => i^k % m).eraseDups

theorem residue_mem {m : Nat} (hm : m > 0) (k x : Nat) :
    x^k % m ∈ residues m k := by
  apply List.mem_eraseDups.mpr
  exact List.mem_map.mpr ⟨x%m,List.mem_range.mpr (Nat.mod_lt _ hm),
    by rw [Nat.pow_mod x k m]⟩

theorem unit_sixth (x : Nat) (h : x%3 ≠ 0) : x^6%9 = 1 := by
  have e : ∀ t ∈ List.range 9, t%3 ≠ 0 → t^6%9 = 1 := by decide +kernel
  rw [Nat.pow_mod x 6 9]
  exact e _ (List.mem_range.mpr (Nat.mod_lt x (by decide))) (by omega)

theorem first_mixed (x y z : Nat) (hy : y%3 ≠ 0) (hz : z%3 ≠ 0) :
    x^3 + 3*y^6 ≠ 17*z^6 ∧ x^3 + 17*z^6 ≠ 3*y^6 ∧
    3*y^6 + 17*z^6 ≠ x^3 := by
  have e : ∀ t ∈ residues 9 3,
      (t+3)%9 ≠ 8 ∧ (t+8)%9 ≠ 3 ∧ 2 ≠ t := by decide +kernel
  have hn := e _ (residue_mem (by decide : 9 > 0) 3 x)
  have a := unit_sixth y hy
  have b := unit_sixth z hz
  refine ⟨?_,?_,?_⟩
  all_goals
    intro h
    have h' := congrArg (fun n : Nat => n%9) h
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod,a,b] at h'
  · apply hn.1
    simpa only [Nat.mod_mod] using h'
  · apply hn.2.1
    simpa only [Nat.mod_mod] using h'
  · exact hn.2.2 h'

theorem double_sieve (x y z : Nat) (hy : y%3 ≠ 0) (hz : z%3 ≠ 0)
    (hp : y^6%7 ≠ 0 ∨ z^6%7 ≠ 0) :
    9*x^3 + y^6 ≠ 17*z^6 ∧ 9*x^3 + 17*z^6 ≠ y^6 ∧
    y^6 + 17*z^6 ≠ 9*x^3 := by
  have a := unit_sixth y hy
  have b := unit_sixth z hz
  have e : ∀ t ∈ residues 7 3, ∀ u ∈ residues 7 6, ∀ v ∈ residues 7 6,
      (u+17*v)%7 = (9*t)%7 → u = 0 ∧ v = 0 := by decide +kernel
  refine ⟨?_,?_,?_⟩
  · intro h
    have h' := congrArg (fun n : Nat => n%9) h
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod,a,b] at h'
    omega
  · intro h
    have h' := congrArg (fun n : Nat => n%9) h
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod,a,b] at h'
    omega
  · intro h
    have h' := congrArg (fun n : Nat => n%7) h
    have q := e _ (residue_mem (by decide : 7 > 0) 3 x)
      _ (residue_mem (by decide : 7 > 0) 6 y) _ (residue_mem (by decide : 7 > 0) 6 z)
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod] at q h'
    have w := q h'
    exact hp.elim (fun p => p w.1) (fun p => p w.2)

theorem quartic_signs (x y z : Nat) (hx : x^4%5 ≠ 0) (hz : z^4%5 ≠ 0)
    (ho : x^4%16 ≠ 0 ∨ y^4%16 ≠ 0 ∨ z^4%16 ≠ 0) :
    x^4 + 5*y^4 ≠ 11*z^4 ∧ x^4 + 11*z^4 ≠ 5*y^4 := by
  constructor
  · have e : ∀ t ∈ residues 16 4, ∀ u ∈ residues 16 4, ∀ v ∈ residues 16 4,
        (t+5*u)%16 = (11*v)%16 → t = 0 ∧ u = 0 ∧ v = 0 := by decide +kernel
    have q := e _ (residue_mem (by decide : 16 > 0) 4 x)
      _ (residue_mem (by decide : 16 > 0) 4 y) _ (residue_mem (by decide : 16 > 0) 4 z)
    intro h
    have h' := congrArg (fun n : Nat => n%16) h
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod] at q h'
    have w := q h'
    exact ho.elim (fun p => p w.1)
      (fun s => s.elim (fun p => p w.2.1) (fun p => p w.2.2))
  · have e : ∀ t ∈ residues 5 4, ∀ u ∈ residues 5 4, ∀ v ∈ residues 5 4,
        (t+11*v)%5 = (5*u)%5 → t = 0 ∨ v = 0 := by decide +kernel
    have q := e _ (residue_mem (by decide : 5 > 0) 4 x)
      _ (residue_mem (by decide : 5 > 0) 4 y) _ (residue_mem (by decide : 5 > 0) 4 z)
    intro h
    have h' := congrArg (fun n : Nat => n%5) h
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod] at q h'
    exact (q h').elim hx hz

theorem surviving_sign : 5*1^4+11*1^4 = (2:Nat)^4 := by decide

#print axioms residue_mem
#print axioms unit_sixth
#print axioms first_mixed
#print axioms double_sieve
#print axioms quartic_signs
#print axioms surviving_sign

end MixedDegreeSieve
