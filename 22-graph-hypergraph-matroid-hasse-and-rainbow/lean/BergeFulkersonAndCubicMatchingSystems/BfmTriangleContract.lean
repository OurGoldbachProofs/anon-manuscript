import BergeFulkersonAndCubicMatchingSystems.BfmTriangleLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace Flower

theorem balCount {x : Fin 6 → Dir} (hx : Balanced x) (d : Dir) :
    count6 (fun i => isD d (x i)) = 2 := by
  cases d
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2

theorem balTurn {x : Fin 6 → Dir} (hx : Balanced x) : Balanced (fun i => turn (x i)) := by
  have h (d : Dir) : count6 (fun i => isD d (turn (x i))) = 2 := by
    have eq (y : Dir) : isD d (turn y) = isD (turn d) y := by cases d <;> cases y <;> rfl
    simp only [eq]
    exact balCount hx _
  exact ⟨h .z, h .f, h .r⟩

theorem pairBudget (x y w p : Fin 6 → Nat)
    (hx : count6 x = 2) (hy : count6 y = 2) (hw : count6 w = 2)
    (ht : ∀ i, x i + 2 * p i ≤ y i + w i) : count6 p ≤ 1 := by
  unfold count6 at *
  have a := ht 0
  have b := ht 1
  have c := ht 2
  have d := ht 3
  have e := ht 4
  have g := ht 5
  omega

theorem uniqueCharge (p : Fin 6 → Nat) (h : count6 p ≤ 1) {i j : Fin 6}
    (a : p i = 1) (b : p j = 1) : i = j := by
  unfold count6 at h
  have atSlot (k : Fin 6) (u : p k = 1) :
      (k = 0 ∧ p 0 = 1) ∨ (k = 1 ∧ p 1 = 1) ∨ (k = 2 ∧ p 2 = 1) ∨
      (k = 3 ∧ p 3 = 1) ∨ (k = 4 ∧ p 4 = 1) ∨ (k = 5 ∧ p 5 = 1) := by
    have eq : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases eq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [u]
  have ai := atSlot i a
  have bj := atSlot j b
  omega

def rot (s : Star Dir) : Star Dir := (s.2.1, s.2.2, s.1)

theorem Triangle.rotated {s : Star Dir} {x y w : Dir} (h : Triangle s x y w) :
    Triangle (rot s) y w x := ⟨h.2.1,h.2.2,h.1⟩

def Starts (s : Star Dir) := s.1 = Dir.z ∧ s.2.1 ≠ Dir.z ∧ s.2.2 = turn s.2.1

theorem someStart (s : Star Dir) (h : Legal s) :
    Starts s ∨ Starts (rot s) ∨ Starts (rot (rot s)) := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> revert h <;> unfold Starts <;> decide

theorem uniqueAtFirst (s : Fin 6 → Star Dir) (x y w : Fin 6 → Dir)
    (ht : ∀ i, Triangle (s i) (x i) (y i) (w i))
    (hx : Balanced x) (hy : Balanced y) (hw : Balanced w)
    {i j : Fin 6} (a : Starts (s i)) (b : s i = s j) : i = j := by
  let d := (s i).2.1
  let p := fun k => (decide (s k = (Dir.z,d,turn d))).toNat
  have bd : count6 p ≤ 1 :=
    pairBudget _ _ _ p (balCount hx d) (balCount hy d) (balCount hw d)
      (fun k => firstCharge d a.2.1 _ _ _ _ _ _ (ht k))
  have eq : s i = (Dir.z,d,turn d) := Prod.ext a.1 (Prod.ext rfl a.2.2)
  have pi : p i = 1 := by simp [p, eq]
  have pj : p j = 1 := by simp [p, ← b, eq]
  exact uniqueCharge p bd pi pj

theorem contractInjective (s : Fin 6 → Star Dir) (x y w : Fin 6 → Dir)
    (ht : ∀ i, Triangle (s i) (x i) (y i) (w i))
    (hx : Balanced x) (hy : Balanced y) (hw : Balanced w)
    (hs : ∀ i, Legal (s i)) : Function.Injective s := by
  intro i j eq
  rcases someStart _ (hs i) with a | a | a
  · exact uniqueAtFirst s x y w ht hx hy hw a eq
  · exact uniqueAtFirst (fun k => rot (s k)) y w x
      (fun k => (ht k).rotated) hy hw hx a (congrArg rot eq)
  · exact uniqueAtFirst (fun k => rot (rot (s k))) w x y
      (fun k => (ht k).rotated.rotated) hw hx hy a (congrArg rot (congrArg rot eq))

end Flower

end Bfm
