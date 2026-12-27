import ListEdgeColoringPfaffianAndBurnsideSystems.LecStarterResidue
import ListEdgeColoringPfaffianAndBurnsideSystems.LecDelta

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Cyclic
variable {p : ℕ} [Fact p.Prime]

abbrev Half (p : ℕ) := {x : ZMod p // x.val < (-x).val}

theorem half_ne (i : Half p) : i.val ≠ 0 := by
  intro h
  have hi := i.property
  simp [h] at hi

theorem half_opposite (i j : Half p) : i.val ≠ -j.val := by
  intro h
  have hi := i.property
  rw [h, neg_neg] at hi
  exact (not_lt_of_ge hi.le) j.property

def reps (p : ℕ) : Option (Half p × Bool) → ZMod p
  | none => 0
  | some (i, false) => i.val
  | some (i, true) => -i.val

theorem cover (hp : Odd p) : Function.Bijective (reps p) := by
  constructor
  · rintro (_ | ⟨i, _ | _⟩) (_ | ⟨j, _ | _⟩) h <;>
      simp [reps, half_ne, Ne.symm (half_ne _), half_opposite, neg_eq_iff_eq_neg] at h ⊢
    all_goals exact Subtype.ext h
  intro x
  by_cases hx : x = 0
  · exact ⟨none, hx.symm⟩
  rcases lt_trichotomy x.val (-x).val with h | h | h
  · exact ⟨some (⟨x, h⟩, false), rfl⟩
  · exact (ZMod.ne_neg_self hp hx (ZMod.val_injective _ h)).elim
  exact ⟨some (⟨-x, by simpa using h⟩, true), neg_neg _⟩

noncomputable def index (hp : Odd p) := Equiv.ofBijective (reps p) (cover hp)

def positions (f : Layers.Starter p) : Half p → ZMod p := fun i => f.val i.val

theorem encode (hp : Odd p) (f : Layers.Starter p) :
    Delta.col Subtype.val (positions f) = f.val ∘ index hp := by
  funext a
  rcases a with _ | ⟨i, _ | _⟩
  · exact f.property.1.symm
  · rfl
  exact (f.property.2 i.val).symm

theorem positions_inj (hp : Odd p) : Function.Injective (positions (p := p)) := by
  intro f g h
  apply Subtype.ext
  apply Equiv.ext
  intro x
  obtain ⟨i, rfl⟩ := (index hp).surjective x
  exact congrFun ((encode hp f).symm.trans (by rw [h, encode hp])) i

end Cyclic

end Lec
