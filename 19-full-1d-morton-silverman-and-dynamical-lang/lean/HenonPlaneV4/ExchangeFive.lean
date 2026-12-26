import Init

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace FiveWayExchange

def selected (x y z w : Nat) : Prop := ¬ (x = y ∧ x = z ∧ x = w)

/-- The ten entries refer to the triples ABC, ABD, ACD, BCD, ABE,
ACE, BCE, ADE, BDE, CDE. -/
theorem threeBlocked {a b c d e f g h i j : Nat}
    (start : selected a b c d)
    (x : ¬ selected d g i j) (y : ¬ selected c f h j) (z : ¬ selected b e h i) :
    b = d ∧ c = d ∧ e = d ∧ f = d ∧ g = d ∧ h = d ∧ i = d ∧ j = d ∧
      a ≠ d ∧ selected a e f g := by
  unfold selected at *
  omega

theorem exactlyTwo {a u : Nat} (h : a ≠ u) :
    selected a u u u ∧ ¬ selected u u u u := by
  unfold selected
  omega

/-- The special slots have respective offsets 0,1,2. -/
def row (H t s i : Nat) : Nat :=
  match i with
  | 0 => H+t+1
  | 1 => H+(t+1-1)
  | 2 => H+(t+2-2)
  | _ => H+min t s

theorem translation (H t s i h : Nat) :
    row H (t+h) (s+h) i = row H t s i + h := by
  unfold row
  split <;> omega

theorem pinned (H t s r : Nat) (hs : t+2 < s) (hr : s < r) (hh : r < H+t) :
    let a := row H t s 0
    let u := row H t s 1
    let v := row H t r 2
    let w := row H t s 3
    s < r ∧ r < u ∧ selected a u v w ∧ selected a v u w ∧
    ¬selected u v w w ∧ ¬selected u u w v ∧ ¬selected v w v w := by
  simp only [row, selected, Nat.add_sub_cancel, Nat.min_eq_left (show t ≤ s by omega)]
  simp [hh, hr]

theorem countLoss (n c : Nat) (hn : c+2 ≤ n) :
    3 ^ (n-c-1) * 3 ^ (c+1) = 3 ^ n ∧ 3 ^ (n-c-1) ≥ 3 := by
  constructor
  · rw [← Nat.pow_add, show n-c-1+(c+1)=n by omega]
  · exact Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ n-c-1)

#print axioms threeBlocked
#print axioms exactlyTwo
#print axioms translation
#print axioms pinned
#print axioms countLoss
end FiveWayExchange
