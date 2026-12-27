import BrauerManinLifting.Examples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BrauerManinLifting
namespace Symbols

/-- Bounded binary exponentiation on natural representatives. -/
def power (p b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n => ((power p b k (n/2))^2 * b^(n%2)) % p

theorem power_spec (p b k n : ℕ) (h : n < 2^k) :
    (power p b k n : ZMod p) = (b : ZMod p)^n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    rw [show n = 0 by omega,power,Nat.cast_one,pow_zero]
  | succ k ih =>
    rw [pow_succ] at h
    rw [power,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ih (n/2) (by omega),
      Nat.cast_pow,← pow_mul,← pow_add,show n/2*2+n%2 = n by omega]

def bit (p b : ℕ) : ZMod 2 :=
  if power p b 24 (p/2) = 1 then 0 else 1

theorem bit_spec {p : ℕ} [Fact p.Prime] (b : ℕ)
    (size : p < 2^25) (nz : (b : ZMod p) ≠ 0) :
    bit p b = 0 ↔ IsSquare (b : ZMod p) := by
  have hp := (Fact.out : p.Prime).two_le
  have hb : power p b 24 (p/2) < p := by
    rw [power]
    exact Nat.mod_lt _ (by omega)
  rw [ZMod.euler_criterion p nz,← power_spec p b 24 (p/2) (by omega)]
  have cast : ((power p b 24 (p/2) : ℕ) : ZMod p) = 1 ↔ power p b 24 (p/2) = 1 := by
    constructor
    · intro e
      have a := congrArg ZMod.val e
      rw [ZMod.val_cast_of_lt hb,show (1:ZMod p) = ((1:ℕ) : ZMod p) by simp,
        ZMod.val_cast_of_lt (by omega)] at a
      exact a
    intro e
    simp [e]
  simp [cast,bit]

variable {I : Type} [Fintype I]

def lap (p : Option I → ℕ) (x : Option I → ZMod 2) (i : Option I) :=
  ∑ j, bit (p i) (p j) * (x i - x j)

def equations (p : Option I → ℕ) : Set ((Option I → ZMod 2) × (Option I → ZMod 2)) :=
  {w | ∀ i, lap p w.1 i + bit (p i) (p i-2)*w.1 i + bit (p i) 2*w.2 i = 0 ∧
            lap p w.2 i + bit (p i) 2*w.1 i + bit (p i) 2*w.2 i = 0}

def leaves (s : I → ℕ) (c : ℕ) := fun i : Option I => i.elim c s

theorem identify (s : I → ℕ) (c : ℕ) (a : ZMod 2)
    (hc : bit c (c-2) = a ∧ bit c 2 = 1)
    (hl : ∀ i, bit (s i) (s i-2) = 0 ∧ bit (s i) 2 = 0 ∧
      bit (s i) c = 1 ∧ bit c (s i) = 1)
    (pair : ∀ i j, i ≠ j → bit (s i) (s j) = 0) :
    equations (leaves s c) = Coupling.star I a := by
  have l (x : Option I → ZMod 2) (i : I) :
      lap (leaves s c) x (some i) = x (some i) - x none := by
    rw [lap,Fintype.sum_option]
    have sm : (∑ j, bit (s i) (s j) * (x (some i)-x (some j))) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases e : i = j
      · simp [e]
      rw [pair i j e,zero_mul]
    simpa [leaves,(hl i).2.2.1] using congrArg (fun z => x (some i)-x none+z) sm
  have y (x : Option I → ZMod 2) :
      lap (leaves s c) x none = ∑ i, (x none - x (some i)) := by
    rw [lap,Fintype.sum_option]
    simp [leaves,fun i => (hl i).2.2.2]
  ext w
  simp only [equations,Set.mem_ofPred_eq,Option.forall,y,l,Coupling.star]
  simp [leaves,hc.1,hc.2,fun i => (hl i).1,fun i => (hl i).2.1]
  rw [forall_and]
  tauto

def pool : Finset ℕ := {9840833,1913,2393,3137}

set_option maxHeartbeats 2000000 in
theorem labels :
    (∀ p ∈ pool, p < 2^25 ∧ bit p (p-2) = 0 ∧ bit p 2 = 0 ∧ bit p 17 = 0 ∧
      bit p 3 = 1 ∧ bit 3 p = 1 ∧ bit p 5 = 1 ∧ bit 5 p = 1) ∧
    (∀ p ∈ pool, ∀ q ∈ pool, p ≠ q → bit p q = 0) := by
  decide +kernel

theorem linked (S : Finset ℕ) (h : S ⊆ pool) :
    Nat.card ↥(equations (leaves (fun i : ↥S => i.val) 3)) = 1 ∧
    Nat.card ↥(equations (leaves (fun i : ↥S => i.val) 5)) = 2 := by
  let s := fun i : ↥S => i.val
  have l := fun i : ↥S => labels.1 i.val (h i.property)
  have b (i j : ↥S) (ne : i ≠ j) : bit (s i) (s j) = 0 :=
    labels.2 _ (h i.property) _ (h j.property) (fun e => ne (Subtype.ext e))
  have u := identify s 3 0 (by decide) (fun i =>
    ⟨(l i).2.1,(l i).2.2.1,(l i).2.2.2.2.1,(l i).2.2.2.2.2.1⟩) b
  have v := identify s 5 1 (by decide) (fun i =>
    ⟨(l i).2.1,(l i).2.2.1,(l i).2.2.2.2.2.2⟩) b
  rw [u,v]
  exact Coupling.counts ↥S

end Symbols

end BrauerManinLifting
