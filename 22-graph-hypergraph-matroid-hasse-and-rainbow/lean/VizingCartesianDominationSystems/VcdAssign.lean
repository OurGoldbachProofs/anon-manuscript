import VizingCartesianDominationSystems.VcdRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {W : Type*} (H : SimpleGraph W) (U Q : Finset W)

def Assignment (f : W → W) := ∀ x ∈ U, f x ∈ Q ∧ Near H x (f x)

theorem assign (hc : Covers H U Q) : ∃ f, Assignment H U Q f := by
  classical
  have ex : ∀ x, ∃ z, x ∈ U → z ∈ Q ∧ Near H x z := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨z,hz,he⟩ := hc x hx
      exact ⟨z,fun _ => ⟨hz,he⟩⟩
    · exact ⟨x,fun h => (hx h).elim⟩
  exact ⟨fun x => (ex x).choose, fun x => (ex x).choose_spec⟩

noncomputable def cell (f : W → W) (z : W) := select U (fun x => f x = z)

variable {V : Type*} [Fintype V] [Fintype W]

omit [Fintype W] in
theorem sum_cells {U Q : Finset W} {f : W → W} (ha : Assignment H U Q f)
    (D : Finset (V × W)) :
    ∑ z ∈ Q, mass D (cell U f z) = mass D U :=
  sum_fibers U Q f (fun x hx => (ha x hx).1) _

noncomputable def missingCount (G : SimpleGraph V) (D : Finset (V × W)) (f : W → W)
    (x : V) := (select Q fun z => x ∈ missed G (project D (cell U f z))).card

omit [Fintype W] in
theorem sum_missing (G : SimpleGraph V) (D : Finset (V × W)) (f : W → W) :
    ∑ x, missingCount U Q G D f x =
      ∑ z ∈ Q, (missed G (project D (cell U f z))).card := by
  unfold missingCount
  rw [count_swap]
  exact Finset.sum_congr rfl fun z _ => congrArg Finset.card (by ext; simp [selected])

end VizingCartesianDominationSystems
