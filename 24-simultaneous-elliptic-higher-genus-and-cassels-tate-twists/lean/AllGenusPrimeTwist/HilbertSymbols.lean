import AllGenusPrimeTwist.SymplecticSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Hilbert reciprocity in rational square-class coordinates.
Generators are minus one, two and a finite list of distinct odd primes. -/
noncomputable section
namespace AllGenusPrimeTwist.Symbols
open Symplectic
open scoped Classical
abbrev F := ZMod 2

def bit (p : ℕ) (x : ZMod p) : F := if IsSquare x then 0 else 1

def sign (p : ℕ) : F := if p % 4 = 3 then 1 else 0

def five (p : ℕ) : F := if p % 8 = 1 ∨ p % 8 = 7 then 0 else 1

theorem minus (p : ℕ) [Fact p.Prime] : bit p (-1) = sign p := by
  simp [bit,sign,ZMod.exists_sq_eq_neg_one_iff,ite_not]

theorem two (p : ℕ) [Fact p.Prime] (h : p ≠ 2) : bit p 2 = five p := by
  simp [bit,five,ZMod.exists_sq_eq_two_iff h]

theorem opposite {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (h : p ≠ 2) (k : q ≠ 2) (e : p ≠ q) :
    bit p q + bit q p = sign p * sign q := by
  have oddp := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : p.Prime)).mpr h
  have oddq := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : q.Prime)).mpr k
  by_cases hp : p % 4 = 1
  · have eq := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp k
    simp [bit,eq,sign,hp]
    split <;> decide
  by_cases hq : q % 4 = 1
  · have eq := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq h
    simp [bit,eq,sign,hq]
    split <;> decide
  have hp' : p % 4 = 3 := by omega
  have hq' : q % 4 = 3 := by omega
  have eq := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp' hq' e
  by_cases s : IsSquare (p : ZMod q) <;> simp [bit,eq,s,sign,hp',hq']

abbrev Slot (ι : Type) := Option (Option ι)

variable {ι : Type} (p : ι → ℕ)

def negative : Slot ι → F
  | none => 1
  | _ => 0

def dyad : Slot ι → F × F × F
  | none => (1,0,0)
  | some none => (0,0,1)
  | some (some i) => (sign (p i),five (p i),0)

def dyadicPair (x y : F × F × F) := x.1*y.1 + x.2.1*y.2.2 + x.2.2*y.2.1

def unit (i : ι) : Slot ι → F
  | none => bit (p i) (-1)
  | some none => bit (p i) 2
  | some (some j) => bit (p i) (p j)

variable [DecidableEq ι]
def val (i : ι) : Slot ι → F
  | some (some j) => if i = j then 1 else 0
  | _ => 0

def Hilbert : Slot ι → Slot ι → Slot ι → F
  | none, a, b => negative a * negative b
  | some none, a, b => dyadicPair (dyad p a) (dyad p b)
  | some (some i), a, b =>
    unit p i a * val i b + (unit p i b + sign (p i) * val i b) * val i a

variable [Fintype ι]
theorem valuation_sum (v : ι → F) (a : Slot ι) :
    ∑ i, v i * val i a = match a with
    | some (some j) => v j
    | _ => 0 := by
  rcases a with _|(_|i) <;> simp [val,mul_ite]

theorem product_formula (hp : ∀ i, (p i).Prime)
    (ho : ∀ i, p i ≠ 2) (hi : Function.Injective p) (a b : Slot ι) :
    ∑ v, Hilbert p v a b = 0 := by
  have h1 (i) : bit (p i) (-1) = sign (p i) := @minus _ ⟨hp i⟩
  have h2 (i) : bit (p i) 2 = five (p i) := @two _ ⟨hp i⟩ (ho i)
  rw [Fintype.sum_option,Fintype.sum_option]
  simp only [Hilbert,Finset.sum_add_distrib]
  rw [valuation_sum (fun i => unit p i a) b,
      valuation_sum (fun i => unit p i b + sign (p i) * val i b) a]
  rcases a with _|(_|i) <;> rcases b with _|(_|j) <;>
    simp [negative,dyad,dyadicPair,unit,h1,h2,val,CharTwo.add_self_eq_zero]
  by_cases e : i = j
  · subst j
    have sq (x : ℕ) : sign x * sign x = sign x := by unfold sign; split <;> simp
    simp [sq,bit,CharTwo.add_self_eq_zero]
  have eq := @opposite (p i) (p j) ⟨hp i⟩ ⟨hp j⟩ (ho i) (ho j) (hi.ne e)
  simp only [e,ite_false,add_zero]
  rw [add_comm (bit (p j) _),eq,CharTwo.add_self_eq_zero]

theorem all_places (hp : ∀ i, (p i).Prime)
    (ho : ∀ i, p i ≠ 2) (hi : Function.Injective p)
    {J : Type} [Fintype J] (x y : Slot ι → PlaneSum J F) :
    ∑ v, atPlace (Hilbert p) x y v = 0 :=
  reciprocity _ (product_formula p hp ho hi) x y

end AllGenusPrimeTwist.Symbols
end
