import Init

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV6.SplitPairs

/- Python checks the complete incidence and corner enumeration.
   The table contains the resulting ordered pairs of strict support masks.
   Columns run fastest, with the first row in the low nibble. -/
def survivors : List (Nat × Nat) :=
  [(0x159f,0xfa62), (0x174d,0xe8b2), (0x195f,0xf6a2),
   (0x359f,0xcaf8), (0x359f,0xcaf9), (0x35f9,0xca8f), (0x35f9,0xca9f)]

def row (x i : Nat) : Nat := (x >>> (4 * i)) &&& 15

def center (x : Nat) : Nat := if x = 0x35f9 then 1 else 0

/-- A complete central row and two other rows hitting singleton columns.
    The dimensions and singleton-column indices are inputs. -/
def twoLeaves (x : Nat) : Bool :=
  row x (center x) == 15 &&
  ((row x (center x ^^^ 1) &&& 14) != 0) &&
  ((row x (center x ^^^ 2) &&& 14) != 0)

theorem supports :
    ∀ p ∈ survivors, (p.1 ||| p.2) = 65535 ∧
      ((p.1 = 0x174d ∧ p.2 = 0xe8b2) ∨ twoLeaves p.1 = true) := by
  decide +kernel

/-- Normalise the central row to zero by translation. Inputs are the
    generators of its common lines with rows 1 and 2 and the four
    base-four digits of the dimensions at the canonical scalar plane. -/
def menuData : List (Nat × Nat × Nat) :=
  [(18,36,102), (18,36,103), (18,37,89), (18,37,86),
   (18,44,89), (18,44,86), (18,45,153), (18,45,157),
   (27,36,102), (27,36,118), (27,37,149), (27,37,101),
   (27,44,149), (27,44,101), (27,45,153), (27,45,217)]

/-- A binary common line kills the two columns of the scalar 4
    separately. The two forbidden coordinates form the mask 9. -/
theorem commonLines :
    ∀ d ∈ menuData, d.1 &&& 9 = 0 → d.2.1 &&& 9 = 0 →
      d.1 = 18 ∧ d.2.1 = 36 ∧ d.2.2 ≠ 2 + 4 + 16 + 64 := by
  decide +kernel

/-- Both exceptional cells have dimension two.  The two projected
    generators 2 and 16 on the left span all scalar-2 inputs.  On the
    right the coefficient-of-4 projection has one common column line. -/
theorem twoProjections :
    ((260 : Nat).testBit 2 = true ∧ (260 : Nat).testBit 8 = true) ∧
      (2 : Nat) ^^^ 16 = 18 ∧
      ∀ a ∈ [2,16], (a : Nat) &&& 36 = 0 ∧ (a ^^^ 36) &&& 36 = 36 := by
  decide +kernel

/-- Values of the row annihilating the common right column on a binary
    basis.  If the row vanishes on both images under I + correction,
    the correction has a constant nonzero row, violating row rigidity.
    The implication for constant rows is a hypothesis. -/
theorem commonColumn {K : Type} (a b x y z : K)
    (nonzero : a ≠ z ∨ b ≠ z)
    (rigid : x = a → y = b → x = z ∧ y = z)
    (left : x = a) (right : y = b) : False := by
  have h := rigid left right
  exact nonzero.elim (fun e => e (left.symm.trans h.1)) (fun e => e (right.symm.trans h.2))

/-- End of the argument conditional on the finite reduction and
    the two geometric implications. -/
theorem intersection {α K : Type} (U V : α → Prop)
    (reduce : (¬ ∃ x, U x ∧ V x) → ∃ p ∈ survivors,
      (twoLeaves p.1 = true →
        ∃ d ∈ menuData, d.1 &&& 9 = 0 ∧ d.2.1 &&& 9 = 0 ∧ d.2.2 = 86) ∧
      (p.1 = 0x174d → p.2 = 0xe8b2 → (260 : Nat).testBit 2 = true →
        (260 : Nat).testBit 8 = true → ∃ a b x y z : K,
          (a ≠ z ∨ b ≠ z) ∧ (x = a → y = b → x = z ∧ y = z) ∧ x = a ∧ y = b)) :
    ∃ x, U x ∧ V x := by
  apply Classical.byContradiction
  intro h
  obtain ⟨p, hp, hs, ht⟩ := reduce h
  rcases (supports p hp).2 with h | h
  · obtain ⟨a, b, x, y, z, hn, hr, hx, hy⟩ := ht h.1 h.2 twoProjections.1.1 twoProjections.1.2
    exact commonColumn a b x y z hn hr hx hy
  · obtain ⟨d, hd, hx, hy, he⟩ := hs h
    exact (commonLines d hd hx hy).2.2 he

end NumberFieldTwoTorsionV6.SplitPairs
