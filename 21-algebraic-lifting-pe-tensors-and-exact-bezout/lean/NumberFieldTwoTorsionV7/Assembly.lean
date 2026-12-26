import NumberFieldTwoTorsionV7.Targets
import NumberFieldTwoTorsionV7.Envelope
import NumberFieldTwoTorsionV7.Quartets
import NumberFieldTwoTorsionV7.Six
import NumberFieldTwoTorsionV7.RootFactors
import NumberFieldTwoTorsionV7.Residue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace NumberFieldTwoTorsionV7
open Truth Envelope

def Includes (x : Nat) : Prop := ∃ m, Cover m ∧ m &&& x = m

theorem count_mono (n x y : Nat) (h : x &&& y = x) : count n x ≤ count n y := by
  induction n generalizing x y with
  | zero => simp [count]
  | succ n ih =>
    have e := Nat.testBit_and x y 0
    rw [h, Nat.testBit_zero, Nat.testBit_zero] at e
    have a : x % 2 ≤ y % 2 := by
      by_contra! u
      simp [show x % 2 = 1 by omega, show y % 2 = 0 by omega] at e
    rw [count,count,Nat.and_one_is_mod,Nat.and_one_is_mod]
    exact Nat.add_le_add a (ih _ _ (by rw [← Nat.shiftRight_and_distrib,h]))

theorem all_pairs (x y : Nat) (hx : Includes x) (hy : Includes y) :
    14 ≤ weight x ∧ x &&& y ≠ 0 := by
  obtain ⟨m,hm,ex⟩ := hx
  obtain ⟨n,hn,ey⟩ := hy
  refine ⟨le_trans (lower _ hm) (count_mono 32 _ _ ex),?_⟩
  intro h
  apply intersect m n hm hn
  calc
    m &&& n = (m &&& x) &&& (n &&& y) := by rw [ex,ey]
    _ = (m &&& n) &&& (x &&& y) := by
      rw [← Nat.and_assoc,Nat.and_right_comm m x n,Nat.and_assoc]
    _ = 0 := by rw [h,Nat.and_zero]

/-- Move the real sign within each dyadic fibre. -/
def byDyadic (x : Nat) : Nat :=
  let b := fun i j => (x >>> (i+8*j)) &&& 1
  let row := fun i => join (b i) 1
  join row 4 + (join (fun i => row (4+i)) 4 <<< 16)

theorem sharp_six :
    (∀ x y, Includes x → Includes y → 14 ≤ weight x ∧ x &&& y ≠ 0) ∧
    (∃ x y z, Includes x ∧ Includes y ∧ Includes z ∧
      x = byDyadic Six.value0 ∧ y = byDyadic Six.value1 ∧ z = byDyadic Six.value2 ∧
      weight x = 14 ∧ x &&& y &&& z = 0) := by
  refine ⟨all_pairs,0xffee00,0x1f616176,0x7616161f,⟨0xffee00,.inl ?_,?_⟩,
    ⟨0x17616176,.inl ?_,?_⟩,⟨0x76161617,.inl ?_,?_⟩,?_⟩
  all_goals decide +kernel

theorem two_quartets :
    Quartets.value2_0 &&& Quartets.value2_1 &&& Quartets.value2_2 &&& Quartets.value2_3 = 0 ∧
    Quartets.value5_0 &&& Quartets.value5_1 &&& Quartets.value5_2 &&& Quartets.value5_3 = 0 :=
  ⟨Quartets.obstruction2.1,Quartets.obstruction5.1⟩

end NumberFieldTwoTorsionV7

