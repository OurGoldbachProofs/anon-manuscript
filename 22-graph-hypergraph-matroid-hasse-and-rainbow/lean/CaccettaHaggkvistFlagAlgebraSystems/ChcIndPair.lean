import CaccettaHaggkvistFlagAlgebraSystems.ChcLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace CSS

variable {V : Type} (A : V → V → Prop) (X Y : Finset V)

/-- Number of ordered pairs in a rectangle that satisfy a relation. -/
noncomputable def mass : ℕ := ∑ x ∈ X, (localOut A Y x).card

def gap (x y : V) : Prop := y ≠ x ∧ ¬ A x y ∧ ¬ A y x

theorem gap_symm (x y : V) : gap A x y ↔ gap A y x :=
  ⟨fun h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩, fun h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩⟩

theorem gaps_mass : gaps A X = mass (gap A) X X := by
  unfold gaps mass
  refine Finset.sum_congr rfl fun x _ => congrArg Finset.card ?_
  ext y
  simp [gap]

theorem mass_flip : mass A X Y = mass (fun x y => A y x) Y X := by
  classical
  simp only [mass, localOut, Finset.card_filter]
  exact Finset.sum_comm

theorem gap_mass_flip : mass (gap A) X Y = mass (gap A) Y X := by
  rw [mass_flip]
  have e : (fun x y => gap A y x) = gap A := funext fun x => funext fun y =>
    propext (gap_symm A y x)
  rw [e]

variable {X Y}

theorem mass_union [DecidableEq V] (hd : Disjoint X Y) (Z : Finset V) :
    mass A (X ∪ Y) Z = mass A X Z + mass A Y Z :=
  Finset.sum_union hd

theorem mass_union_right [DecidableEq V] (hd : Disjoint X Y) (Z : Finset V) :
    mass A Z (X ∪ Y) = mass A Z X + mass A Z Y := by
  rw [mass_flip A Z (X ∪ Y), mass_flip A Z X, mass_flip A Z Y, mass_union _ hd]

theorem mass_square [DecidableEq V] (hd : Disjoint X Y) :
    mass A (X ∪ Y) (X ∪ Y) =
      mass A X X + mass A Y Y + mass A X Y + mass A Y X := by
  rw [mass_union A hd, mass_union_right A hd, mass_union_right A hd]
  omega

theorem gaps_union [DecidableEq V] (hd : Disjoint X Y) :
    gaps A (X ∪ Y) = gaps A X + gaps A Y + 2 * mass (gap A) Y X := by
  rw [gaps_mass, mass_square _ hd, gaps_mass, gaps_mass, gap_mass_flip A X Y]
  omega

theorem mass_mono {B : V → V → Prop}
    (h : ∀ x ∈ X, ∀ y ∈ Y, A x y → B x y) : mass A X Y ≤ mass B X Y := by
  refine Finset.sum_le_sum fun x hx => Finset.card_le_card fun y hy => ?_
  obtain ⟨hy', e⟩ := mem_localOut.mp hy
  exact mem_localOut.mpr ⟨hy', h x hx y hy' e⟩

theorem mass_eq {B : V → V → Prop}
    (h : ∀ x ∈ X, ∀ y ∈ Y, A x y ↔ B x y) : mass A X Y = mass B X Y :=
  le_antisymm (mass_mono A fun x hx y hy => (h x hx y hy).mp)
    (mass_mono B fun x hx y hy => (h x hx y hy).mpr)

theorem mass_zero (h : ∀ x ∈ X, ∀ y ∈ Y, ¬A x y) : mass A X Y = 0 := by
  refine Finset.sum_eq_zero fun x hx => Finset.card_eq_zero.mpr
    (Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
  exact h x hx y (mem_localOut.mp hy).1 (mem_localOut.mp hy).2

end CSS

end Chc
