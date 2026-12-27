import BergeFulkersonAndCubicMatchingSystems.BfmFlowerOrientation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

/-! The template traverses X,Y,Z, followed by k repetitions of X,W.
Both Z and W return to X. A certificate consists of 24 six-entry words. -/

inductive Phase
  | x | y | z | w
  deriving DecidableEq

inductive Link : Phase → Phase → Prop
  | xy : Link .x .y
  | yz : Link .y .z
  | zx : Link .z .x
  | xw : Link .x .w
  | wx : Link .w .x

variable {k : Nat}

def phase (i : Col k) : Phase :=
  if i.val = 0 then .x else if i.val = 1 then .y else if i.val = 2 then .z
  else if i.val % 2 = 1 then .x else .w

theorem linked (i : Col k) : Link (phase (prev i)) (phase i) := by
  simp only [phase, prev]
  split_ifs <;> first | constructor | contradiction | omega

def row (a b c d e last : Dir) (i : Fin 6) : Dir :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => last

def word : Phase → Bar → Fin 6 → Dir
  | .x, .ab => row .f .f .z .z .r .r
  | .x, .bc => row .r .r .f .f .z .z
  | .x, .bd => row .z .z .r .r .f .f
  | .x, .aa => row .z .f .r .f .r .z
  | .x, .cd => row .r .z .z .f .f .r
  | .x, .dc => row .r .f .r .z .z .f
  | .y, .ab => row .r .z .f .r .z .f
  | .y, .bc => row .z .r .z .f .f .r
  | .y, .bd => row .f .f .r .z .r .z
  | .y, .aa => row .r .f .z .z .r .f
  | .y, .cd => row .r .z .r .f .f .z
  | .y, .dc => row .z .f .r .f .z .r
  | .z, .ab => row .z .r .r .f .f .z
  | .z, .bc => row .r .z .f .z .r .f
  | .z, .bd => row .f .f .z .r .z .r
  | .z, .aa => row .r .z .r .f .z .f
  | .z, .cd => row .r .f .z .f .r .z
  | .z, .dc => row .z .f .r .z .f .r
  | .w, .ab => row .r .r .z .z .f .f
  | .w, .bc => row .z .z .f .f .r .r
  | .w, .bd => row .f .f .r .r .z .z
  | .w, .aa => row .r .z .r .f .z .f
  | .w, .cd => row .r .f .z .f .r .z
  | .w, .dc => row .z .f .r .z .f .r

theorem allWords (p : Phase) (t : Bar) : Balanced (word p t) := by
  unfold Balanced Twice
  cases p <;> cases t <;> decide +kernel

def view (p q : Phase) (i : Fin 6) : Node → Star Dir
  | .a => (turn (word q .ab i), word q .aa i, turn (word p .aa i))
  | .b => (word q .ab i, word q .bc i, word q .bd i)
  | .c => (turn (word q .bc i), word q .cd i, turn (word p .dc i))
  | .d => (turn (word q .bd i), word q .dc i, turn (word p .cd i))

theorem localLaw (p q : Phase) (h : Link p q) (u : Node) :
    ∀ i : Fin 6, Legal (view p q i u) := by
  unfold Legal One
  cases h <;> cases u <;> decide +kernel

def code (j : Fin 6) (e : Edge k) : Dir := word (phase e.1) e.2 j

theorem codeView (i : Col k) (u : Node) (j : Fin 6) :
    atVertex (graph k) src (code j) (i, u) = view (phase (prev i)) (phase i) j u := by
  have hp : prev i ≠ i := by
    intro h
    exact nextNe i (by rw [← h, nextPrev, h])
  cases u <;> simp [atVertex, outward, graph, src, code, view, hp]

theorem orientedFlower (k : Nat) : Directed (graph k) src := by
  refine ⟨code, ?_, fun e => allWords (phase e.1) e.2⟩
  rintro j ⟨i, u⟩
  rw [codeView]
  exact localLaw _ _ (linked i) u j

theorem flowerBF (k : Nat) : BF (graph k) := directedBF (orientedFlower k)

theorem flowerFive (k : Nat) : Five (graph k) := bfFive (flowerBF k)

theorem flowerFR (k : Nat) : FR (graph k) := bfFR (flowerBF k)

end Bfm.Flower
