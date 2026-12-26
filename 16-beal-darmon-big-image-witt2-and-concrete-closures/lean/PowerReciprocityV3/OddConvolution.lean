import PowerReciprocityV3.OddTapes
import PowerReciprocityV3.OddPacking
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 400

namespace OddHilbert
open Finset

section
variable {p q : ℕ} {K : Type*} [Field K] {ζ : K}

def evaluation (p : ℕ) (z : K) (v : VectorQ) : K :=
  ∑ i ∈ range p, (atCoeff v i : K) * z^i

theorem table_eval (p : ℕ) (z : K) (f : ℕ → ℕ) :
    evaluation p z (table p f) = ∑ i ∈ range p, (f i : K) * z^i := by
  refine sum_congr rfl ?_
  intro i hi
  simp [atCoeff, table, mem_range.mp hi]

theorem table_sum (p : ℕ) (f : ℕ → ℕ) :
    ((table p f).sum : K) = ∑ i ∈ range p, (f i : K) := by
  induction p with
  | zero => simp [table]
  | succ p ih =>
    rw [sum_range_succ, ← ih]
    simp [table, List.range_succ]

theorem monomial_eval {k : ℕ} (hk : k < p) (z : K) :
    evaluation p z (monomial p k) = z^k := by
  rw [monomial, table_eval]
  simp [ite_mul, hk]

theorem reduceCoeff (K : Type*) [Field K] (q n : ℕ) [CharP K q] :
    ((n % q : ℕ) : K) = (n : K) := by
  have h := congrArg (Nat.cast : ℕ → K) (Nat.mod_add_div n q)
  simpa [CharP.cast_eq_zero K q] using h

theorem factor_eval [CharP K q] (hq : 0 < q) {i : ℕ} (hi : i < p) (z : K) (t : ℕ) :
    evaluation p z (factor p q t i) = 1 - (t : K) * z^i := by
  rw [factor, table_eval]
  have hp : 0 < p := Nat.zero_lt_of_lt hi
  simp only [Nat.cast_add, add_mul, sum_add_distrib]
  simp [ite_mul, hp, hi, Nat.cast_sub (Nat.mod_lt t hq).le,
    reduceCoeff, sub_eq_add_neg]

theorem reduceIndex (h : IsPrimitiveRoot ζ p) (n : ℕ) : ζ ^ (n % p) = ζ ^ n := by
  rw [h.eq_orderOf, pow_mod_orderOf]

/-- For fixed j the two reindexings i-j and i+j of the range are inverse. -/
theorem shift_sum (h : IsPrimitiveRoot ζ p) {j : ℕ} (hj : j < p) (a : K) (v : VectorQ) :
    (∑ i ∈ range p, a * (atCoeff v ((i+p-j)%p) : K) * ζ^i) =
      a * ζ^j * evaluation p ζ v := by
  rw [evaluation, mul_sum]
  have hp : 0 < p := Nat.zero_lt_of_lt hj
  refine sum_bij' (fun i _ => (i+p-j)%p) (fun i _ => (i+j)%p)
    (fun i _ => mem_range.mpr (Nat.mod_lt _ hp)) (fun i _ => mem_range.mpr (Nat.mod_lt _ hp))
    ?_ ?_ ?_
  · intro i hi
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
      Nat.mod_eq_of_lt (mem_range.mp hi)]
  · intro i hi
    have hi' := mem_range.mp hi
    by_cases hq : i+j < p
    · rw [Nat.mod_eq_of_lt hq, show i+j+p-j = i+p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi']
    · rw [Nat.mod_eq_sub_mod (by omega : p ≤ i+j), Nat.mod_eq_of_lt (by omega : i+j-p < p),
        show i+j-p+p-j=i by omega, Nat.mod_eq_of_lt hi']
  · intro i _
    have e : ζ^j * ζ^((i+p-j)%p) = ζ^i := by
      rw [reduceIndex h, ← pow_add, Nat.add_sub_of_le (by omega : j ≤ i+p),
        pow_add, h.pow_eq_one, mul_one]
    rw [mul_mul_mul_comm, e]

theorem convolution_eval [CharP K q] (h : IsPrimitiveRoot ζ p) (x y : VectorQ) :
    evaluation p ζ (convolution p q x y) = evaluation p ζ x * evaluation p ζ y := by
  rw [convolution_eq, expanded, table_eval, evaluation, sum_mul]
  simp only [reduceCoeff, table_sum, Nat.cast_mul, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j hj => shift_sum h (mem_range.mp hj) _ y

theorem squarePower_eval [CharP K q] (h : IsPrimitiveRoot ζ p) (hp : 0 < p)
    (x : VectorQ) (fuel n : ℕ) (hn : n < 2^fuel) :
    evaluation p ζ (squarePower p q x fuel n) = (evaluation p ζ x)^n := by
  induction fuel generalizing n with
  | zero =>
    have hn' : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
    rw [hn', squarePower, monomial_eval hp, pow_zero, pow_zero]
  | succ k ih =>
    rw [squarePower]
    by_cases h0 : n = 0
    · subst n
      simp [monomial_eval hp]
    rw [pow_succ] at hn
    have hi := ih (n / 2) (by omega)
    simp only [h0, ↓reduceIte]
    split
    · rw [convolution_eval h, hi, ← pow_add, show n/2+n/2 = n by omega]
    · rw [convolution_eval h, convolution_eval h, hi, ← pow_add, ← pow_succ',
        show n/2+n/2+1 = n by omega]

theorem indexBound {i : ℕ} (hi : i ∈ indices p) : i < p := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  have := List.mem_range.mp hj
  omega

/-- A vector checked modulo the cyclotomic polynomial has the prescribed
value at every primitive root. The common difference c is unrestricted. -/
theorem residue_eval {a : Entry} [CharP K a.q] (h : IsPrimitiveRoot ζ p)
    (hp : 1 < p) (hr : residues p a) :
    evaluation p ζ (squarePower p a.q (base p a.q a.t) 400 (exponent p a)) =
      ζ^(a.f * a.E) := by
  rw [hr, table_eval]
  simp only [reduceCoeff, Nat.cast_add, add_mul, sum_add_distrib]
  rw [← mul_sum, h.geom_sum_eq_zero hp, mul_zero, zero_add]
  have hk : (a.f*a.E)%p < p := Nat.mod_lt _ (by omega)
  have hm := monomial_eval hk ζ
  rw [monomial, table_eval] at hm
  exact hm.trans (reduceIndex h _)

/-- Multiplying the local factors with inverse weights converts the exponents
measured relative to ζ^i to exponents relative to the same ζ. -/
theorem weighted_eval {a : Entry} [CharP K a.q] (h : IsPrimitiveRoot ζ p)
    (hp : 1 < p) (hq : 0 < a.q) (hi : indicesOK p)
    (e : ℕ → ℕ)
    (he : ∀ i ∈ indices p, (1 - (a.t : K)*ζ^i) ^ exponent p a = (ζ^i)^(e i)) :
    evaluation p ζ (base p a.q a.t) ^ exponent p a =
      ζ^((indices p).map e).sum := by
  unfold base
  suffices hs : ∀ l : List ℕ, (∀ i ∈ l, i ∈ indices p) →
      evaluation p ζ (l.foldr (fun i v =>
        convolution p a.q (squarePower p a.q (factor p a.q a.t i) 400 (inverseIndex p i)) v)
        (monomial p 0)) ^ exponent p a = ζ^(l.map e).sum from hs _ fun _ => id
  intro l
  induction l with
  | nil => simp [monomial_eval (by omega : 0 < p)]
  | cons i l ih =>
    intro hl
    have hmem := hl i List.mem_cons_self
    obtain ⟨hf, hinv⟩ := hi i hmem
    rw [List.foldr_cons, convolution_eval h, mul_pow, ih (fun j hj => hl j (List.mem_cons_of_mem i hj)),
      List.map_cons, List.sum_cons, pow_add]
    congr 1
    rw [squarePower_eval h (by omega) _ _ _ hf, factor_eval hq (indexBound hmem),
      ← pow_mul, mul_comm (inverseIndex p i), pow_mul, he i hmem, ← pow_mul, mul_comm (e i), pow_mul,
      ← pow_mul ζ i (inverseIndex p i), ← reduceIndex h (i * inverseIndex p i), hinv, pow_one]

/-- Hilbert exponent identity in O4 at one prime. The order f of q mod p
and its invertibility are checked separately. -/
theorem exponent_identity {a : Entry} [CharP K a.q] {A : ℕ}
    (h : IsPrimitiveRoot ζ p) (hp : 1 < p) (hi : indicesOK p) (ha : valid p A a)
    (e : ℕ → ℕ)
    (he : ∀ i ∈ indices p, (1 - (a.t : K)*ζ^i) ^ exponent p a = (ζ^i)^(e i)) :
    ((indices p).map e).sum % p = (a.f * a.E) % p := by
  obtain ⟨hq, _, _, _, _, _, _, _, _, hf, hr, _⟩ := ha
  have hp' : 0 < p := by omega
  apply h.pow_inj (Nat.mod_lt _ hp') (Nat.mod_lt _ hp')
  rw [reduceIndex h, reduceIndex h, ← weighted_eval h hp (by omega) hi e he,
    ← squarePower_eval h hp' _ 400 _ hf, residue_eval h hp hr]

end
#print axioms table_eval
#print axioms table_sum
#print axioms monomial_eval
#print axioms reduceCoeff
#print axioms factor_eval
#print axioms reduceIndex
#print axioms shift_sum
#print axioms convolution_eval
#print axioms squarePower_eval
#print axioms indexBound
#print axioms residue_eval
#print axioms weighted_eval
#print axioms exponent_identity
end OddHilbert
