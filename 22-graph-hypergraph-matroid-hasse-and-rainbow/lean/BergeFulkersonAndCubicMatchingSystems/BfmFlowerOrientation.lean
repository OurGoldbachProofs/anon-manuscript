import BergeFulkersonAndCubicMatchingSystems.BfmFlowerGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

/-! A direction is recorded relative to a fixed source on each edge.
The zero entry is the edge omitted from the directed 2-factor. -/

inductive Dir
  | z | f | r
  deriving DecidableEq

def turn : Dir → Dir
  | .z => .z
  | .f => .r
  | .r => .f

theorem turnInvolutive (d : Dir) : turn (turn d) = d := by cases d <;> rfl

def Legal (s : Star Dir) : Prop :=
  One (· == Dir.z) s ∧ One (· == Dir.f) s ∧ One (· == Dir.r) s

def Balanced (d : Fin 6 → Dir) : Prop :=
  Twice (fun i (_ : Unit) => d i == Dir.z) () ∧
  Twice (fun i (_ : Unit) => d i == Dir.f) () ∧
  Twice (fun i (_ : Unit) => d i == Dir.r) ()

variable {V E : Type} [DecidableEq V]

/-- A direction points outward if its arrow begins at the given endpoint. -/
def outward (tail : E → V) (d : E → Dir) (v : V) (e : E) : Dir :=
  if tail e = v then d e else turn (d e)

def atVertex (g : V → Star E) (tail : E → V) (d : E → Dir) (v : V) : Star Dir :=
  (outward tail d v (g v).1, outward tail d v (g v).2.1, outward tail d v (g v).2.2)

/-- Exactly one incoming and one outgoing edge per vertex per row.
Every edge is traversed twice in each direction across all rows. -/
def Directed (g : V → Star E) (tail : E → V) : Prop :=
  ∃ D : Fin 6 → E → Dir, (∀ j v, Legal (atVertex g tail (D j) v)) ∧
    ∀ e, Balanced (fun j => D j e)

theorem outwardZero (tail : E → V) (d : E → Dir) (v : V) (e : E) :
    (outward tail d v e == Dir.z) = (d e == Dir.z) := by
  unfold outward
  split
  · rfl
  · cases d e <;> rfl

theorem directedBF {g : V → Star E} {tail : E → V} (h : Directed g tail) : BF g := by
  obtain ⟨D, hv, he⟩ := h
  refine ⟨fun j e => D j e == Dir.z, fun j v => ?_, fun e => (he e).1⟩
  have hz := (hv j v).1
  simp only [One, atVertex, outwardZero] at hz
  exact hz

end Bfm.Flower
