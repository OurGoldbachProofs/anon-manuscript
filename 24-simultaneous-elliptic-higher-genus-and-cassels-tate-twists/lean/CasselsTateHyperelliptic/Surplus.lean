import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CasselsTateHyperelliptic
open Module LinearMap
variable {F U H : Type} [Field F] [AddCommGroup U] [Module F U] [FiniteDimensional F U]
  [AddCommGroup H] [Module F H] [FiniteDimensional F H]

-- The local intersection with B is the fixed space of the restricted involution.
theorem half_fixed (N : H →ₗ[F] H) (L : Submodule F H)
    (stable : ∀ x ∈ L, N x ∈ L) (zero : ∀ x, N (N x) = 0) :
    finrank F L ≤ 2 * finrank F (L ⊓ ker N : Submodule F H) := by
  let f := N.comp L.subtype
  have he : (ker f).map L.subtype = (L ⊓ ker N : Submodule F H) := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.property,ha⟩
    · rintro ⟨a,b⟩
      exact ⟨⟨x,a⟩,b,rfl⟩
  have hs : range f ≤ L ⊓ ker N := by
    rintro _ ⟨x,rfl⟩
    exact ⟨stable _ x.property, zero _⟩
  have h := Submodule.finrank_mono hs
  have k := f.finrank_range_add_finrank_ker
  have b := (Submodule.equivMapOfInjective L.subtype L.subtype_injective (ker f)).finrank_eq
  rw [he] at b
  omega

variable {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module F (V i)] [∀ i, FiniteDimensional F (V i)]

-- U is the global B-valued input. V i is its full local target.
def restrictMap (loc : ∀ i, U →ₗ[F] V i) (L : ∀ i, Submodule F (V i)) :
    U →ₗ[F] (∀ i, V i ⧸ L i) :=
  LinearMap.pi (fun i => (L i).mkQ.comp (loc i))

omit [FiniteDimensional F U] [Fintype ι] [∀ i, FiniteDimensional F (V i)] in
theorem local_conditions (loc : ∀ i, U →ₗ[F] V i) (L : ∀ i, Submodule F (V i)) (x : U) :
    x ∈ ker (restrictMap loc L) ↔ ∀ i, loc i x ∈ L i := by
  rw [mem_ker, funext_iff]
  simp [restrictMap]

-- Twice the inequality allows half-integral local surpluses as well.
theorem surplus (loc : ∀ i, U →ₗ[F] V i) (L : ∀ i, Submodule F (V i))
    (balance : 2 * finrank F U = ∑ i, finrank F (V i)) :
    (∑ i, (2 * (finrank F (L i) : ℤ) - (finrank F (V i) : ℤ))) ≤
      2 * (finrank F (ker (restrictMap loc L)) : ℤ) := by
  have r := (restrictMap loc L).finrank_range_add_finrank_ker
  have h := Submodule.finrank_le (range (restrictMap loc L))
  rw [finrank_pi_fintype] at h
  have e : (∑ i, finrank F (V i ⧸ L i)) + (∑ i, finrank F (L i)) = 2 * finrank F U := by
    rw [balance, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (L i).finrank_quotient_add_finrank
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum]
  omega

theorem fresh_bound (loc : ∀ i, U →ₗ[F] V i) (L : ∀ i, Submodule F (V i))
    (balance : 2 * finrank F U = ∑ i, finrank F (V i))
    (S T : Submodule F H) (hT : T ≤ S)
    (j : (ker (restrictMap loc L)) →ₗ[F] H) (inj : Function.Injective j)
    (old : range j ≤ S) (fresh : Disjoint (range j) T) :
    (∑ i, (2 * (finrank F (L i) : ℤ) - (finrank F (V i) : ℤ))) ≤
      2 * ((finrank F S : ℤ) - (finrank F T : ℤ)) := by
  have d := (range j).finrank_sup_add_finrank_inf_eq T
  rw [fresh.eq_bot, finrank_bot, finrank_range_of_inj inj] at d
  have e := Submodule.finrank_mono (sup_le old hT)
  have b := surplus loc L balance
  omega

#print axioms half_fixed
#print axioms local_conditions
#print axioms surplus
#print axioms fresh_bound
end CasselsTateHyperelliptic
