import GraphMatroidFrontierCore.Pinned
import GraphMatroidFrontierCore.OddOrder
namespace GraphMatroidFrontier

def points : List (Point (ZMod 2)) :=
  [((0,0),0),((0,0),1),((0,1),0),((0,1),1),((1,0),0),((1,0),1),((1,1),0),((1,1),1)]

theorem pointsAll (x : Point (ZMod 2)) : x ∈ points := by
  rcases x with ⟨⟨a,b⟩,c⟩
  have h : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide +kernel
  rcases h a with rfl|rfl <;> rcases h b with rfl|rfl <;> rcases h c with rfl|rfl <;>
    decide +kernel

set_option maxHeartbeats 4000000 in
theorem tableEight (a b : ZMod 2) :
    search (op (factor a b)) points points.tail [0] [op (factor a b) 0 0] = 48 := by
  have h : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide +kernel
  rcases h a with rfl|rfl <;> rcases h b with rfl|rfl <;> decide +kernel

theorem nonabelianEight {G : Type*} [Group G] [Finite G] (n : Nat.card G = 2^3)
    (nc : ¬IsMulCommutative G) : Total G = 384 := by
  obtain ⟨D⟩ := pairExists n nc
  obtain ⟨u,hx⟩ := D.zsur (smallCenter n nc).1 (powersCentral n nc D.x)
  obtain ⟨v,hy⟩ := D.zsur (smallCenter n nc).1 (powersCentral n nc D.y)
  let e := Equiv.ofBijective D.word
    (D.wordInj.bijective_of_nat_card_le (by rw [n]; simp [Point,V]))
  have he : ∀ x y, e (op (factor u v) x y) = e x * e y :=
    fun x y => (D.wordMul hx.symm hy.symm x y).symm
  have z : (0 : Point (ZMod 2)) :: points.tail = points := rfl
  rw [pointedCount _ e he 0 0 points.tail (by rw [z]; decide +kernel) (by rw [z]; exact pointsAll),
    z,tableEight]
  simp [Point,V]

theorem nonabelianCube {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (n : Nat.card G = p^3) (nc : ¬IsMulCommutative G) : p^7 ∣ Total G := by
  have h := (Fact.out : p.Prime).two_le
  by_cases e : p = 2
  · subst p
    rw [nonabelianEight n nc]
    decide
  exact oddCube n nc (by omega)

end GraphMatroidFrontier
