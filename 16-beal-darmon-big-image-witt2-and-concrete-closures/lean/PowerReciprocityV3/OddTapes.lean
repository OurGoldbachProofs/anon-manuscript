import PowerReciprocityV3.OddCircuit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace OddHilbert

def norm (p A : Nat) (x y : Int) : Int := x^p - A * y^p

def wild (p A B : Nat) (x y : Int) : Prop :=
  norm p A x y ^ (p-1) % ↑(p*p) = (B : Int)^(p-1) % ↑(p*p)

instance (p A B : Nat) (x y : Int) : Decidable (wild p A B x y) := by
  unfold wild
  infer_instance

def weight (p : Nat) (xs : List Entry) := (xs.map Entry.E).sum % p

abbrev indicesOK (p : Nat) : Prop :=
  ∀ i ∈ indices p, inverseIndex p i < 2^400 ∧ i * inverseIndex p i % p = 1

abbrev valid (p A : Nat) (a : Entry) : Prop :=
  1 < a.q ∧ a.q ≠ p ∧ a.t < a.q ∧ a.t^p % a.q = A % a.q ∧
  0 < a.f ∧ a.f < p ∧ a.q ^ a.f % p = 1 ∧
  (∀ i ∈ indices a.f, a.q ^ i % p ≠ 1) ∧
  a.E < p ∧ exponent p a < 2^400 ∧ residues p a ∧ (a.t = 1 ∨ a.t^p % a.q ≠ 1)

theorem valid7 : valid 7 2 test7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, residue7, ?_⟩ <;> decide +kernel

#print axioms valid7

theorem valid19 : valid 19 2 test19 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, residue19, ?_⟩ <;> decide +kernel

#print axioms valid19

theorem valid23 : valid 23 2 test23 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, residue23, ?_⟩ <;> decide +kernel

#print axioms valid23


end OddHilbert
