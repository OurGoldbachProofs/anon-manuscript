import Init

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace OddHilbert

abbrev VectorQ := List Nat

def atCoeff (v : VectorQ) (i : Nat) : Nat := v[i]?.getD 0

def table (p : Nat) (f : Nat → Nat) : VectorQ := (List.range p).map f

def expanded (p q : Nat) (x y : VectorQ) : VectorQ :=
  table p fun i => ((table p fun j => atCoeff x j * atCoeff y ((i+p-j)%p)).sum) % q

def radix (p q : Nat) := p*(q*q)+2

def packAux (q b : Nat) : Nat → VectorQ → Nat
  | 0, _ => 0
  | _+1, [] => 0
  | n+1, a::x => a % q + b * packAux q b n x

def packed (p q : Nat) (x : VectorQ) := packAux q (radix p q) p x

/-- Kronecker substitution, wrapped modulo B^p - 1. Each output
coefficient has room for all p products before reducing modulo q. -/
def convolution (p q : Nat) (x y : VectorQ) : VectorQ :=
  if q = 0 then expanded p q x y else
    let b := radix p q
    let z := (packed p q x * packed p q y) % (b^p-1)
    table p fun i => (z / b^i % b) % q

def monomial (p k : Nat) : VectorQ := table p fun j => if j = k then 1 else 0

def factor (p q t i : Nat) : VectorQ :=
  table p fun j => (if j = 0 then 1 else 0) + (if j = i then q - t%q else 0)

def squarePower (p q : Nat) (x : VectorQ) : Nat → Nat → VectorQ
  | 0, _ => monomial p 0
  | fuel + 1, n =>
    if n = 0 then monomial p 0 else
    let y := squarePower p q x fuel (n / 2)
    let z := convolution p q y y
    if n % 2 = 0 then z else convolution p q x z

def indices (p : Nat) := table (p-1) (· + 1)

def inverseIndex (p i : Nat) := i^(p-2) % p

def base (p q t : Nat) : VectorQ :=
  (indices p).foldr (fun i v =>
    convolution p q (squarePower p q (factor p q t i) 400 (inverseIndex p i)) v)
      (monomial p 0)

structure Entry where
  q : Nat
  t : Nat
  f : Nat
  E : Nat
  c : Nat
deriving DecidableEq

def exponent (p : Nat) (a : Entry) := (a.q ^ a.f - 1) / p

/-- The coefficient difference from T^(fE mod p) is c Φ_p(T). -/
def residues (p : Nat) (a : Entry) : Prop :=
  squarePower p a.q (base p a.q a.t) 400 (exponent p a) =
    table p (fun j => (a.c + if j = (a.f * a.E) % p then 1 else 0) % a.q)

instance (p : Nat) (a : Entry) : Decidable (residues p a) := by
  unfold residues
  infer_instance

def test7 : Entry := ⟨541,346,3,2,0⟩

theorem residue7 : residues 7 test7 := by decide +kernel

#print axioms residue7

def test19 : Entry := ⟨389,306,9,7,0⟩

theorem residue19 : residues 19 test19 := by decide +kernel

#print axioms residue19

def test23 : Entry := ⟨81967,2002,11,11,0⟩

theorem residue23 : residues 23 test23 := by decide +kernel

#print axioms residue23


end OddHilbert
