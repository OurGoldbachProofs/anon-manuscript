import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignLine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Complete

variable {d : ℕ}

/-- Upper triangular indices. The diagonal represents the star of none. -/
abbrev Edge (d : ℕ) := {ij : Fin d × Fin d // ij.1 ≤ ij.2}

def edge (i j : Fin d) : Edge d := ⟨(min i j, max i j), min_le_max⟩

theorem edge_swap (i j : Fin d) : edge i j = edge j i := by
  simp [edge, min_comm, max_comm]

theorem edge_sorted (i j : Fin d) (h : i ≤ j) : edge i j = ⟨(i, j), h⟩ := by
  simp [edge, min_eq_left h, max_eq_right h]

theorem edge_self (e : Edge d) : edge e.val.1 e.val.2 = e :=
  edge_sorted _ _ e.property

theorem edge_injective (i : Fin d) : Function.Injective (edge i) := by
  intro j k h
  have he := congrArg Subtype.val h
  change (min i j, max i j) = (min i k, max i k) at he
  rw [Prod.mk.injEq] at he
  simp only [min_def, max_def] at he
  split_ifs at he <;> omega

def readFlag : Edge d × Bool → Option (Fin d) × Fin d
  | (e, false) => (some e.val.1, e.val.2)
  | (e, true) =>
    (if e.val.1 = e.val.2 then none else some e.val.2, e.val.1)

def makeFlag : Option (Fin d) × Fin d → Edge d × Bool
  | (none, i) => (edge i i, true)
  | (some i, j) => (edge i j, decide (j < i))

theorem make_read (z : Edge d × Bool) : makeFlag (readFlag z) = z := by
  rcases z with ⟨⟨⟨i,j⟩, hij⟩, b⟩
  change i ≤ j at hij
  cases b
  · simp [readFlag, makeFlag, edge_sorted i j hij, not_lt_of_ge hij]
  rcases hij.eq_or_lt with rfl | lt
  · simp [readFlag, makeFlag, edge]
  simp [readFlag, makeFlag, lt.ne, lt, edge_swap j i, edge_sorted i j hij]

theorem read_make (z : Option (Fin d) × Fin d) : readFlag (makeFlag z) = z := by
  rcases z with ⟨_ | i, j⟩
  · simp [makeFlag, readFlag, edge]
  rcases le_or_gt i j with le | gt
  · simp [makeFlag, readFlag, edge_sorted i j le, not_lt_of_ge le]
  simp [makeFlag, readFlag, edge_swap i j, edge_sorted j i gt.le, gt, gt.ne]

def flags (d : ℕ) : Sign.Flags (Edge d) (Option (Fin d)) d :=
  ⟨readFlag, makeFlag, make_read, read_make⟩

@[simp] theorem port_some (i j : Fin d) :
    Sign.port (flags d) (some i) j = edge i j := rfl

@[simp] theorem port_none (i : Fin d) :
    Sign.port (flags d) none i = edge i i := rfl

theorem port_injective (v : Option (Fin d)) :
    Function.Injective (Sign.port (flags d) v) := by
  cases v with
  | some i => exact edge_injective i
  | none =>
    intro i j h
    have eq := congrArg Subtype.val h
    simpa [edge] using eq

end Lec.Complete
