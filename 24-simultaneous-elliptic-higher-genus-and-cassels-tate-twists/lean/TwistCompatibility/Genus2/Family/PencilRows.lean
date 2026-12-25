import TwistCompatibility.Genus2.Curves.Validation

namespace TwistCompatibility.Genus2.Curves.Pencil

structure Term where
  a : Nat
  b : Nat
  c : Nat

def encode (t : Term) : Nat := (t.a ^^^ t.c) + ((t.b ^^^ t.c) <<< 20)

def constant (ps : List Nat) (l : List Chart) (p i : Nat) : List Term :=
  (localRows l p i).map fun v => ⟨project ps p v, 0, 0⟩

/-- Coefficients of the projected graph at powers zero, one and two. -/
def variableRows (ps : List Nat) (p : Nat) (A N : List Nat) : List Term :=
  (List.range 4).map fun i =>
    ⟨project ps p ((16 <<< i) + A[i]!), project ps p (1 <<< i), project ps p N[i]!⟩

def gTerms : List Term :=
  let old := CurveG.model.active
  let l := CurveG.charts
  constant old l 0 0 ++ constant old l 2 1 ++ constant old l 3 0 ++ constant old l 23 1 ++
  variableRows old 47 CurveG.base47 CurveG.nil47

def fTerms : List Term :=
  let old := CurveF.model.active
  let l := CurveF.charts
  constant old l 0 0 ++ constant old l 2 1 ++ constant old l 3 0 ++
  variableRows old 7 CurveF.base7 CurveF.nil7 ++ variableRows old 31 CurveF.base31 CurveF.nil31

def valid (t : Term) : Bool := t.a < 2^20 && t.b < 2^20 && t.c < 2^20

theorem encoding :
    gTerms.map encode = CurveG.witness ∧ fTerms.map encode = CurveF.witness ∧
    gTerms.all valid = true ∧ fTerms.all valid = true := by decide +kernel

def endpoint (A N : List Nat) : List Nat :=
  (List.range 4).map fun i => A[i]! ^^^ (1 <<< i) ^^^ N[i]!

def matchSpace (u v : List Nat) : Bool :=
  bounded 8 (u ++ v) && rank u == 4 && rank v == 4 && rank (u ++ v) == 4

def endpoints (l : List Chart) (p : Nat) (A N : List Nat) : Bool :=
  matchSpace (graph A) (localRows l p 0) &&
  matchSpace (graph (endpoint A N)) (localRows l p 1) &&
  let d := (List.range 4).map fun i => (1 <<< i) ^^^ N[i]!
  bounded 4 d && rank d == 4

theorem endpoints_checked :
    endpoints CurveG.charts 47 CurveG.base47 CurveG.nil47 = true ∧
    endpoints CurveF.charts 7 CurveF.base7 CurveF.nil7 = true ∧
    endpoints CurveF.charts 31 CurveF.base31 CurveF.nil31 = true := by decide +kernel

end TwistCompatibility.Genus2.Curves.Pencil
