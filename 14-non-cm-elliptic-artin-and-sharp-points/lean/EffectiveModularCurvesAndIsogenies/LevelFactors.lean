module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
open Finset

/-- Local factors are indexed by the actual positive exponent. -/
def assemble (F : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, F p (n.factorization p)

theorem assemble_one (F : ℕ → ℕ → ℕ) : assemble F 1 = 1 := by
  simp [assemble]

theorem assemble_power {p e : ℕ} (F : ℕ → ℕ → ℕ) (hp : p.Prime) (he : 0 < e) :
    assemble F (p ^ e) = F p e := by
  rw [assemble, Nat.primeFactors_prime_pow he.ne' hp, prod_singleton, Nat.factorization_pow_self hp]

theorem assemble_mul (F : ℕ → ℕ → ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a.Coprime b) : assemble F (a*b) = assemble F a * assemble F b := by
  unfold assemble
  rw [Nat.primeFactors_mul ha hb, prod_union h.disjoint_primeFactors,
    Nat.factorization_mul ha hb]
  congr 1
  · apply prod_congr rfl
    intro p hp
    have hz : p ∉ b.primeFactors := disjoint_left.mp h.disjoint_primeFactors hp
    have hd : ¬p ∣ b := fun d => hz (Nat.mem_primeFactors.mpr
      ⟨(Nat.mem_primeFactors.mp hp).1, d, hb⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · apply prod_congr rfl
    intro p hp
    have hz : p ∉ a.primeFactors := disjoint_right.mp h.disjoint_primeFactors hp
    have hd : ¬p ∣ a := fun d => hz (Nat.mem_primeFactors.mpr
      ⟨(Nat.mem_primeFactors.mp hp).1, d, ha⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hd]

def indexFactor (p e : ℕ) := p ^ (e-1) * (p+1)
def cuspFactor (p e : ℕ) := p ^ (e/2) + p ^ ((e-1)/2)

/-- One plus the quadratic symbol at a prime, including the ramified prime. -/
def rootsTwo (p : ℕ) := if p = 2 then 1 else if p % 4 = 1 then 2 else 0
def rootsThree (p : ℕ) := if p = 3 then 1 else if p % 3 = 1 then 2 else 0
def ellipticFactor (r : ℕ) (f : ℕ → ℕ) (p e : ℕ) :=
  if p = r ∧ 2 ≤ e then 0 else f p

def psi := assemble indexFactor
def cusp := assemble cuspFactor
def nuTwo := assemble (ellipticFactor 2 rootsTwo)
def nuThree := assemble (ellipticFactor 3 rootsThree)

theorem psi_product {n : ℕ} (hn : 0 < n) :
    (psi n : ℚ) = n * ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ)) := by
  unfold psi assemble
  rw [Nat.cast_prod]
  conv_rhs => lhs; rw [Nat.prod_primeFactors_pow_factorization hn.ne', Nat.cast_prod]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
  have he : 0 < n.factorization p := (Nat.mem_primeFactors.mp hp).1.factorization_pos_of_dvd hn.ne' (Nat.mem_primeFactors.mp hp).2.1
  unfold indexFactor
  push_cast
  have ht : (p : ℚ) ^ n.factorization p = (p : ℚ) ^ (n.factorization p - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel he]
  rw [ht]
  field_simp

theorem elliptic_product {r n : ℕ} (hr : r.Prime) (hn : 0 < n) (f : ℕ → ℕ) :
    assemble (ellipticFactor r f) n =
      if r ^ 2 ∣ n then 0 else ∏ p ∈ n.primeFactors, f p := by
  unfold assemble
  simp only [hr.pow_dvd_iff_le_factorization hn.ne']
  split
  next h =>
    apply prod_eq_zero (Nat.mem_primeFactors.mpr
      ⟨hr, dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0))
        ((hr.pow_dvd_iff_le_factorization hn.ne').mpr h), hn.ne'⟩)
    simp [ellipticFactor, h]
  next h =>
    apply prod_congr rfl
    intro p _
    by_cases hp : p = r
    · simp [ellipticFactor, hp, h]
    · simp [ellipticFactor, hp]

theorem elliptic_two_product {n : ℕ} (hn : 0 < n) :
    nuTwo n = if 4 ∣ n then 0 else ∏ p ∈ n.primeFactors, rootsTwo p :=
  elliptic_product Nat.prime_two hn rootsTwo

theorem elliptic_three_product {n : ℕ} (hn : 0 < n) :
    nuThree n = if 9 ∣ n then 0 else ∏ p ∈ n.primeFactors, rootsThree p :=
  elliptic_product Nat.prime_three hn rootsThree

#print axioms assemble_one
#print axioms assemble_power
#print axioms assemble_mul
#print axioms psi_product
#print axioms elliptic_product
#print axioms elliptic_two_product
#print axioms elliptic_three_product
end EffectiveModularCurvesAndIsogenies
