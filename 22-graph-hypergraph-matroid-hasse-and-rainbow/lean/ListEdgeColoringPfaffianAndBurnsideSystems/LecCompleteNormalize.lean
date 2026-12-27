import ListEdgeColoringPfaffianAndBurnsideSystems.LecRounds
import ListEdgeColoringPfaffianAndBurnsideSystems.LecCompleteFlags
import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Complete

variable {d : ℕ}

abbrev Coloring (d : ℕ) := {c // Sign.Proper (flags d) c}

def palette (c : Coloring d) := Sign.localPerm c.property none

def normalize (c : Coloring d) : Rounds (Fin d) :=
  ⟨fun i => (Sign.localPerm c.property (some i)).trans (palette c).symm, by
    constructor
    · intro i
      exact (palette c).symm_apply_apply i
    intro i j
    exact congrArg (palette c).symm (congrArg c.val (edge_swap i j))⟩

theorem normalize_apply (c : Coloring d) (i j : Fin d) :
    (normalize c).row i j = (palette c).symm (c.val (edge i j)) := rfl

def raw (p : Equiv.Perm (Fin d)) (r : Rounds (Fin d)) (e : Edge d) : Fin d :=
  p (r.row e.val.1 e.val.2)

theorem raw_edge (p : Equiv.Perm (Fin d)) (r : Rounds (Fin d)) (i j : Fin d) :
    raw p r (edge i j) = p (r.row i j) := by
  rcases le_total i j with h | h
  · rw [edge_sorted _ _ h]
    rfl
  rw [edge_swap, edge_sorted _ _ h, r.flip i j]
  rfl

theorem raw_proper (p : Equiv.Perm (Fin d)) (r : Rounds (Fin d)) :
    Sign.Proper (flags d) (raw p r) := by
  rintro (_ | i)
  · intro j k h
    simp only [Function.comp_apply, port_none, raw_edge, Rounds.diag] at h
    exact p.injective h
  intro j k h
  simp only [Function.comp_apply, port_some, raw_edge] at h
  exact (r.row i).injective (p.injective h)

def color (p : Equiv.Perm (Fin d)) (r : Rounds (Fin d)) : Coloring d :=
  ⟨raw p r, raw_proper p r⟩

theorem palette_color (p : Equiv.Perm (Fin d)) (r : Rounds (Fin d)) :
    palette (color p r) = p := by
  apply Equiv.ext
  intro i
  change raw p r (edge i i) = p i
  rw [raw_edge, r.diag]

theorem normalize_color (p : Equiv.Perm (Fin d)) (r : Rounds (Fin d)) :
    normalize (color p r) = r := by
  apply Rounds.ext
  intro i j
  rw [normalize_apply, palette_color]
  change p.symm (raw p r (edge i j)) = _
  rw [raw_edge, Equiv.symm_apply_apply]

theorem color_normalize (c : Coloring d) : color (palette c) (normalize c) = c := by
  apply Subtype.ext
  funext e
  change (palette c) ((normalize c).row e.val.1 e.val.2) = _
  rw [normalize_apply, Equiv.apply_symm_apply, edge_self]

/-- The degree factorial enters once, from the free choice of the colours
at the distinguished star. -/
def splitColor (d : ℕ) : Coloring d ≃ Equiv.Perm (Fin d) × Rounds (Fin d) where
  toFun c := (palette c, normalize c)
  invFun z := color z.1 z.2
  left_inv := color_normalize
  right_inv z := Prod.ext (palette_color z.1 z.2) (normalize_color z.1 z.2)

theorem row_palette (c : Coloring d) (i : Fin d) :
    Sign.localPerm c.property (some i) = palette c * (normalize c).row i := by
  apply Equiv.ext
  intro j
  exact ((palette c).apply_symm_apply (c.val (edge i j))).symm

end Lec.Complete
