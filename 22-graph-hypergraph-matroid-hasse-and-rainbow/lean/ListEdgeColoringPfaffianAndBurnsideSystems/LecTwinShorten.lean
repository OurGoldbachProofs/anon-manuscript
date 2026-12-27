import ListEdgeColoringPfaffianAndBurnsideSystems.LecTwinFill

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Layers

variable {d p : ℕ}

theorem option_remove (q : Equiv.Perm (Vertex d)) (hq : q none = none) :
    q.removeNone.optionCongr = q := by
  apply Equiv.ext
  rintro (_ | x)
  · exact hq.symm
  apply Equiv.removeNone_some q
  cases h : q (some x) with
  | none => exact (Option.some_ne_none x (q.injective (h.trans hq.symm))).elim
  | some y => exact ⟨y, rfl⟩

def shorten (r : Square d) (i : Vertex d) : Equiv.Perm (Fin d) :=
  (r.val i * Equiv.swap i none).removeNone

theorem restore (r : Square d) (i : Vertex d) :
    (shorten r i).optionCongr = r.val i * Equiv.swap i none := by
  apply option_remove
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, r.property.1]

theorem shorten_apply (r : Square d) (i : Vertex d) (j : Fin d) :
    some (shorten r i j) = r.val i (Equiv.swap i none (some j)) :=
  congrArg (fun q : Equiv.Perm (Vertex d) => q (some j)) (restore r i)

theorem shorten_symm (r : Square d) (i j : Fin d) :
    shorten r (some i) j = shorten r (some j) i := by
  by_cases h : i = j
  · rw [h]
  apply Option.some.inj
  rw [shorten_apply, shorten_apply,
    Equiv.swap_apply_of_ne_of_ne (by simpa using Ne.symm h) (by simp),
    Equiv.swap_apply_of_ne_of_ne (by simpa using h) (by simp), r.property.2]

theorem shorten_star (r : Square d) (i : Fin d) :
    shorten r (some i) i = shorten r none i := by
  apply Option.some.inj
  rw [shorten_apply, shorten_apply, Equiv.swap_apply_left, Equiv.swap_self, Equiv.refl_apply,
    r.property.2]

def ports (r : Square d) (e : Complete.Edge d) : Fin d :=
  shorten r (some e.val.1) e.val.2

theorem ports_edge (r : Square d) (i j : Fin d) :
    ports r (Complete.edge i j) = shorten r (some i) j := by
  rcases le_total i j with h | h
  · rw [Complete.edge_sorted _ _ h]
    rfl
  rw [Complete.edge_swap, Complete.edge_sorted _ _ h, shorten_symm r i j]
  rfl

theorem ports_at (r : Square d) (i : Vertex d) (j : Fin d) :
    ports r (Sign.port (Complete.flags d) i j) = shorten r i j := by
  cases i with
  | none => rw [Complete.port_none, ports_edge, shorten_star]
  | some i => rw [Complete.port_some, ports_edge]

theorem ports_proper (r : Square d) : Sign.Proper (Complete.flags d) (ports r) := by
  intro i j k h
  rw [Function.comp_apply, Function.comp_apply, ports_at, ports_at] at h
  exact (shorten r i).injective h

def readSquare (r : Square d) : Complete.Coloring d := ⟨ports r, ports_proper r⟩

theorem short_perm (r : Square d) (i : Vertex d) :
    Sign.localPerm (readSquare r).property i = shorten r i :=
  Equiv.ext (ports_at r i)

theorem fill_read (r : Square d) : fillSquare (readSquare r) = r := by
  apply Subtype.ext
  funext i
  change fill (readSquare r) i = _
  rw [fill, short_perm, restore]
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_self]

theorem read_fill (c : Complete.Coloring d) : readSquare (fillSquare c) = c := by
  apply Subtype.ext
  funext e
  have h : shorten (fillSquare c) (some e.val.1) =
      Sign.localPerm c.property (some e.val.1) := by
    let i := some e.val.1
    change (fill c i * Equiv.swap i none).removeNone = _
    rw [fill, mul_assoc, Equiv.swap_mul_self, mul_one, Equiv.removeNone_optionCongr]
  change shorten (fillSquare c) (some e.val.1) e.val.2 = c.val e
  rw [h]
  exact congrArg c.val (Complete.edge_self e)

/-- Erase the diagonal and interpret the remaining entries as edge colours. -/
def squareEquiv (d : ℕ) : Square d ≃ Complete.Coloring d :=
  ⟨readSquare, fillSquare, fill_read, read_fill⟩

end Lec.Layers
