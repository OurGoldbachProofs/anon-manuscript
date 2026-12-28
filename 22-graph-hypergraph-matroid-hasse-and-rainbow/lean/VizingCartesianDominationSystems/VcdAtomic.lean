import Mathlib.Algebra.BigOperators.Pi
import VizingCartesianDominationSystems.VcdWeakDual

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def atom (x : V) := marker {x}

omit [Fintype V] in
theorem atom_value (x y : V) [DecidableEq V] :
    atom x y = if y = x then 1 else 0 := by simp [atom,marker]

omit [Fintype V] in
theorem sum_atoms (S : Finset V) : (∑ x ∈ S, atom x) = marker S := by
  classical
  funext y
  simp [Finset.sum_apply,atom_value,marker]

theorem all_atoms : (∑ x : V, atom x) = 1 := by
  rw [sum_atoms]
  funext y
  simp [marker]

theorem atom_ball (x y : V) :
    ∑ v ∈ ball G y, atom x v = marker (ball G x) y := by
  classical
  simp [atom_value,marker,in_ball,show Near G y x ↔ Near G x y from ⟨turn G,turn G⟩]

theorem atom_norm (x : V) : ∑ y, atom x y = 1 := by simp [atom,marker_sum]

end VizingCartesianDominationSystems
