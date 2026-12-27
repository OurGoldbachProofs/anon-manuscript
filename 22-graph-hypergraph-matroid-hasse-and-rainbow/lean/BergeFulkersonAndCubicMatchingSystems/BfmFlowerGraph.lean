import BergeFulkersonAndCubicMatchingSystems.BfmCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

/-! The column count is 2k+3. Thus k=0 represents the Tietze graph.
The two off-axis rails exchange positions at every step, including the seam. -/

abbrev Col (k : Nat) := Fin (2*k + 3)

variable {k : Nat}

def next (i : Col k) : Col k :=
  ⟨if i.val = 2*k + 2 then 0 else i.val + 1, by split <;> omega⟩

def prev (i : Col k) : Col k :=
  ⟨if i.val = 0 then 2*k + 2 else i.val - 1, by split <;> omega⟩

@[simp] theorem prevNext (i : Col k) : prev (next i) = i := by
  apply Fin.ext
  simp only [prev, next]
  split_ifs <;> first | contradiction | omega

@[simp] theorem nextPrev (i : Col k) : next (prev i) = i := by
  apply Fin.ext
  simp only [prev, next]
  split_ifs <;> omega

theorem nextNe (i : Col k) : next i ≠ i := by
  rw [Ne, Fin.ext_iff]
  simp only [next]
  split_ifs <;> omega

theorem nextNextNe (i : Col k) : next (next i) ≠ i := by
  rw [Ne, Fin.ext_iff]
  simp only [next]
  split_ifs <;> omega

theorem eqPrevIff {i j : Col k} : i = prev j ↔ next i = j :=
  ⟨fun h => by rw [h, nextPrev], fun h => by rw [← h, prevNext]⟩

inductive Node
  | a | b | c | d
  deriving DecidableEq

inductive Bar
  | ab | bc | bd | aa | cd | dc
  deriving DecidableEq

abbrev Vertex (k : Nat) := Col k × Node
abbrev Edge (k : Nat) := Col k × Bar

/-- Spokes point outwards from the hub and rails point from i to i+1. -/
def src (e : Edge k) : Vertex k :=
  (e.1, match e.2 with
    | .ab | .bc | .bd => .b
    | .aa => .a
    | .cd => .c
    | .dc => .d)

def dst (e : Edge k) : Vertex k :=
  match e.2 with
  | .ab => (e.1, .a)
  | .bc => (e.1, .c)
  | .bd => (e.1, .d)
  | .aa => (next e.1, .a)
  | .cd => (next e.1, .d)
  | .dc => (next e.1, .c)

def graph (k : Nat) (v : Vertex k) : Star (Edge k) :=
  match v.2 with
  | .a => ((v.1, .ab), (v.1, .aa), (prev v.1, .aa))
  | .b => ((v.1, .ab), (v.1, .bc), (v.1, .bd))
  | .c => ((v.1, .bc), (v.1, .cd), (prev v.1, .dc))
  | .d => ((v.1, .bd), (v.1, .dc), (prev v.1, .cd))

theorem endpoints (e : Edge k) (v : Vertex k) :
    (e = (graph k v).1 ∨ e = (graph k v).2.1 ∨ e = (graph k v).2.2) ↔
    src e = v ∨ dst e = v := by
  rcases e with ⟨i, t⟩
  rcases v with ⟨j, u⟩
  cases t <;> cases u <;> simp [src, dst, graph, eqPrevIff]

theorem loopless (e : Edge k) : src e ≠ dst e := by
  rcases e with ⟨i, t⟩
  cases t <;> simp [src, dst, Ne.symm (nextNe i)]

theorem starDistinct (v : Vertex k) : (graph k v).1 ≠ (graph k v).2.1 ∧
    (graph k v).1 ≠ (graph k v).2.2 ∧ (graph k v).2.1 ≠ (graph k v).2.2 := by
  rcases v with ⟨i, u⟩
  cases u <;> simp [graph, eqPrevIff, nextNe i]

theorem orderedUnique (e f : Edge k) (h₁ : src e = src f) (h₂ : dst e = dst f) :
    e = f := by
  rcases e with ⟨i, t⟩
  rcases f with ⟨j, u⟩
  have hi : i = j := congrArg Prod.fst h₁
  subst j
  cases t <;> cases u <;> simp_all [src, dst]

theorem noReverse (e f : Edge k) (h₁ : src e = dst f) (h₂ : dst e = src f) : False := by
  rcases e with ⟨i, t⟩
  rcases f with ⟨j, u⟩
  cases t <;> cases u <;> simp [src, dst] at h₁ h₂
  all_goals exact nextNextNe i (by rw [h₂, ← h₁])

/-- The small exceptional column count has a triangle along the axis. -/
theorem triangleThree :
    dst ((0 : Col 0), .aa) = src ((1 : Col 0), .aa) ∧
    dst ((1 : Col 0), .aa) = src ((2 : Col 0), .aa) ∧
    dst ((2 : Col 0), .aa) = src ((0 : Col 0), .aa) := by decide

end Bfm.Flower
