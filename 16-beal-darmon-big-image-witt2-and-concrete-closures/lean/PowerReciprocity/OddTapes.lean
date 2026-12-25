import OddCircuit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace OddHilbert

structure Row where
  u : Int
  v : Nat
  i : Nat
  right : List Entry

def norm (p A : Nat) (x y : Int) : Int := x^p - A * y^p

def wild (p A B : Nat) (x y : Int) : Prop :=
  norm p A x y ^ (p-1) % ↑(p*p) = (B : Int)^(p-1) % ↑(p*p)

instance (p A B : Nat) (x y : Int) : Decidable (wild p A B x y) := by
  unfold wild
  infer_instance

def firstChart (p A B : Nat) : List Nat :=
  (List.range (p*p)).filter (fun i => decide (wild p A B i 1))

def secondChart (p A B : Nat) : List Nat :=
  (List.range p).filter (fun i => decide (wild p A B 1 (i*p : Nat)))

def remainder (p : Nat) (u : Int) := (u % ↑(p*p)).toNat

def weight (p : Nat) (xs : List Entry) := (xs.map Entry.E).sum % p

def modulus (xs : List Entry) := (xs.map Entry.q).prod

abbrev indicesOK (p : Nat) : Prop :=
  ∀ i ∈ indices p, inverseIndex p i < 2^400 ∧ i * inverseIndex p i % p = 1

abbrev valid (p A : Nat) (a : Entry) : Prop :=
  1 < a.q ∧ a.q ≠ p ∧ a.t < a.q ∧ a.t^p % a.q = A % a.q ∧
  0 < a.f ∧ a.f < p ∧ a.q ^ a.f % p = 1 ∧
  (∀ i ∈ indices a.f, a.q ^ i % p ≠ 1) ∧
  a.E < p ∧ exponent p a < 2^400 ∧ residues p a ∧ (a.t = 1 ∨ a.t^p % a.q ≠ 1)

abbrev rowValid (p A R : Nat) (r : Row) : Prop :=
  Int.gcd r.u r.v = 1 ∧ Nat.gcd p r.v = 1 ∧ remainder p (r.u - r.v*r.i) = 0 ∧
  modulus r.right = (norm p A r.u r.v).natAbs ∧
  (∀ a ∈ r.right, valid p A a ∧ r.u % (a.q : Int) = (r.v * (a.t : Int)) % (a.q : Int)) ∧
  weight p r.right = R

/-- Repetitions in the prime lists count multiplicity. We separately prove primality. -/
abbrev certificate (p A B L R : Nat) (left : List Entry) (rows : List Row) : Prop :=
  2 < p ∧ A^p % (p*p) ≠ A % (p*p) ∧ Nat.gcd B (p*A) = 1 ∧ indicesOK p ∧
  firstChart p A B = rows.map Row.i ∧
  secondChart p A B = [] ∧
  modulus left = B ∧
  (∀ a ∈ left, valid p A a ∧ a.q % p ≠ 1 ∧ Nat.gcd p (a.q-1) = 1 ∧
    (left.map Entry.q).count a.q < p) ∧
  weight p left = L ∧ L ≠ R ∧
  ∀ r ∈ rows, rowValid p A R r

def left3 : List Entry := [⟨2,1,2,2,1⟩, ⟨2,1,2,2,1⟩, ⟨5,2,2,2,0⟩]

def rows3 : List Row :=
  [⟨1, 1, 1, [⟨2,1,2,2,1⟩]⟩,
   ⟨-5, 1, 4, List.replicate 7 ⟨2,1,2,2,1⟩⟩,
   ⟨-11, 1, 7, [⟨2,1,2,2,1⟩, ⟨23,12,2,0,0⟩, ⟨29,18,2,0,0⟩]⟩]

def left5 : List Entry := [⟨13,6,4,1,0⟩]

def rows5 : List Row :=
  [⟨3, 1, 3, [⟨241,3,1,3,0⟩]⟩,
   ⟨8, 1, 8, [⟨2,0,4,0,0⟩, ⟨3,2,4,3,0⟩, ⟨43,8,4,4,0⟩, ⟨127,8,4,1,0⟩]⟩,
   ⟨-12, 1, 13, [⟨2,0,4,0,0⟩, ⟨83,71,4,0,0⟩, ⟨1499,1487,2,3,0⟩]⟩,
   ⟨-7, 1, 18, [⟨3,2,4,3,0⟩, ⟨13,6,4,1,0⟩, ⟨431,424,1,4,0⟩]⟩,
   ⟨-2, 1, 23, [⟨2,0,4,0,0⟩, ⟨17,15,4,3,0⟩]⟩]

def left7 : List Entry := [⟨5,3,6,0,0⟩]

def rows7 : List Row :=
  [⟨6, 1, 6, [⟨2,0,3,0,0⟩, ⟨139967,6,3,3,0⟩]⟩,
   ⟨13, 1, 13, [⟨5,3,6,0,0⟩, ⟨67,13,3,1,0⟩, ⟨79,13,3,5,0⟩, ⟨2371,13,6,4,0⟩]⟩,
   ⟨20, 1, 20, [⟨2,0,3,0,0⟩, ⟨3,2,6,3,0⟩, ⟨3,2,6,3,0⟩, ⟨71111111,20,1,4,0⟩]⟩,
   ⟨-22, 1, 27, [⟨2,0,3,0,0⟩, ⟨3,2,6,3,0⟩, ⟨5,3,6,0,0⟩, ⟨83145263,83145241,6,0,0⟩]⟩,
   ⟨-15, 1, 34, [⟨13,11,2,2,0⟩, ⟨37,22,3,2,0⟩, ⟨101,86,6,0,0⟩, ⟨3517,3502,6,6,0⟩]⟩,
   ⟨-8, 1, 41, [⟨2,0,3,0,0⟩, ⟨17,9,6,3,0⟩, ⟨61681,61673,3,0,0⟩]⟩,
   ⟨-1, 1, 48, [⟨3,2,6,3,0⟩]⟩]

theorem table3 : certificate 3 3 20 0 2 left3 rows3 := by decide +kernel
theorem table5 : certificate 5 2 13 1 3 left5 rows5 := by decide +kernel
theorem table7 : certificate 7 2 5 0 3 left7 rows7 := by decide +kernel

#print axioms table3
#print axioms table5
#print axioms table7

end OddHilbert
