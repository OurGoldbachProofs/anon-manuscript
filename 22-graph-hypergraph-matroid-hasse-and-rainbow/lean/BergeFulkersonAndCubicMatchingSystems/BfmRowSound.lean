import BergeFulkersonAndCubicMatchingSystems.BfmLocalTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

/-- Look for a pair in a row of nonzero bytes, each encoded as 1 + x + 16 y. -/
def inRow : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | n+1, r, x, y => !(r == 0) &&
      ((((r-1) % 16 == x) && ((r-1) / 16 % 16 == y)) || inRow n (r / 256) x y)

def eachPair : Nat → Nat → (Nat → Nat → Bool) → Bool
  | 0, _, _ => true
  | n+1, r, f => r == 0 || (f ((r-1) % 16) ((r-1) / 16 % 16) && eachPair n (r / 256) f)

theorem applyPair {n r x y : Nat} {f : Nat → Nat → Bool}
    (m : inRow n r x y = true) (h : eachPair n r f = true) : f x y = true := by
  induction n generalizing r with
  | zero => contradiction
  | succ n ih =>
    simp only [inRow, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at m
    simp only [eachPair, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases m with ⟨ne, m⟩
    rcases h with z | ⟨a, b⟩
    · exact (ne z).elim
    rcases m with ⟨rfl, rfl⟩ | u
    · exact a
    · exact ih u b

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && allBelow n f

theorem applyBelow {n x : Nat} {f : Nat → Bool}
    (hx : x < n) (h : allBelow n f = true) : f x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have a := (Bool.and_eq_true (f n) (allBelow n f)).mp h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with rfl | l
    · exact a.1
    · exact ih l a.2

/-- A legal ordered triple in the Petersen graph, with the first edge distinguished. -/
def Line (a b c : Nat) : Prop := a < 15 ∧ inRow 4 (steps a) b c = true

def lines (f : Nat → Nat → Nat → Bool) : Bool :=
  allBelow 15 fun a => eachPair 4 (steps a) (f a)

theorem applyLine {a b c : Nat} {f : Nat → Nat → Nat → Bool}
    (m : Line a b c) (h : lines f = true) : f a b c = true :=
  applyPair m.2 (applyBelow (f := fun i => eachPair 4 (steps i) (f i)) m.1 h)

def finish (a b : Nat) (f : Nat → Bool) : Bool := third a b == 15 || f (third a b)

theorem lineThird {a b c : Nat} (m : Line a b c) : third a b ≠ 15 ∧ third a b = c := by
  have h : lines (fun i j k => !(third i j == 15) && (third i j == k)) = true := by
    decide +kernel
  simpa only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] using applyLine m h

theorem finishAt {a b c : Nat} {f : Nat → Bool}
    (m : Line a b c) (h : finish a b f = true) : f c = true := by
  obtain ⟨ne, eq⟩ := lineThird m
  rcases (Bool.or_eq_true _ _).mp h with l | r
  · exact (ne (beq_iff_eq.mp l)).elim
  · exact eq ▸ r

end Bfm
