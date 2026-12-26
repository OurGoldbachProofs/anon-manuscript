import Init

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000

namespace FifthPowerPartitions

def fifths (m : Nat) := ((List.range m).map fun i => i^5 % m).eraseDups

abbrev guard (m a b c : Nat) : Prop :=
  ∀ u ∈ fifths m, ∀ v ∈ fifths m, ∀ w ∈ fifths m,
    (a*u+b*v+c*w)%m = 0 → a*u%m = 0 ∧ b*v%m = 0 ∧ c*w%m = 0

theorem allowed (m a : Nat) (hm : m > 0) : a^5 % m ∈ fifths m := by
  apply List.mem_eraseDups.mpr
  exact List.mem_map.mpr ⟨a%m,List.mem_range.mpr (Nat.mod_lt _ hm), by rw [Nat.pow_mod a 5 m]⟩

theorem collapse {m a b c : Nat} (hm : m > 0) (h : guard m a b c)
    (x y z : Nat) (he : (a*x^5+b*y^5+c*z^5)%m = 0) :
    (a*x^5)%m = 0 ∧ (b*y^5)%m = 0 ∧ (c*z^5)%m = 0 := by
  have hh := h _ (allowed m x hm) _ (allowed m y hm) _ (allowed m z hm)
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] at hh he ⊢
  exact hh he

theorem supportPartitions :
    (∀ u ∈ fifths 25, ∀ v ∈ fifths 25, ∀ w ∈ fifths 25,
      (165*u+v+w)%25 = 0 → u = 0) ∧
    guard 11 15 1 11 ∧ guard 11 33 1 5 ∧
    guard 11 11 3 5 ∧ guard 11 55 1 3 := by decide +kernel

theorem sameSign :
    (∀ x ∈ List.range 5, ∀ y ∈ List.range 5, ∀ z ∈ List.range 5,
      (x^4+y^4)%5 = (34*z^4)%5 → x=0 ∧ y=0 ∧ z=0) ∧
      1^4+2^4 = (17:Nat)*1^4 := by decide +kernel

#print axioms allowed
#print axioms collapse
#print axioms supportPartitions
#print axioms sameSign
end FifthPowerPartitions
