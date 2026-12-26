import Char2Symplectic.Valuation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Spectrum
open Polynomial

variable {K : Type*} [Field K]

/-- When the leading powers of two monic polynomials agree far enough,
their difference cannot vanish at too many reduced roots. -/
theorem cancelHigh (P Q : K[X]) (s : Finset K) (n : ℕ)
    (small : (P-Q).natDegree < n) (many : n ≤ s.card)
    (hp : ∀ a ∈ s, P.eval a = 0) (hq : ∀ a ∈ s, Q.eval a = 0) :
    P = Q := by
  classical
  by_contra ne
  have nz : P-Q ≠ 0 := sub_ne_zero.mpr ne
  have sub : s ⊆ (P-Q).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset,mem_roots nz,IsRoot,eval_sub,hp x hx,hq x hx,sub_zero]
  have := (Finset.card_le_card sub).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' _))
  omega

/-- For a quartic factor of the square root, the coefficient in
degree three of the support equation cannot disappear. -/
theorem cubicClash (J M : K[X]) (s : Finset K)
    (many : 8 ≤ s.card) (small : (J-M).natDegree ≤ 6)
    (hit : ∀ a ∈ s, J.eval a = 0 ∧ M.eval a = 0)
    (high : J.coeff 3 ≠ 0) (low : M.coeff 3 = 0) : False := by
  have e := cancelHigh J M s 8 (by omega) many
    (fun a ha => (hit a ha).1) (fun a ha => (hit a ha).2)
  exact high (e.symm ▸ low)

/-- On a translated additive octic, the degree-five term of the
remainder comes from the leading square and the degree-five term. -/
theorem octicClash (u w c : K) (nu : u ≠ 0)
    (rem : u+w*c = 0) : c ≠ 0 := by
  intro z
  rw [z,mul_zero,add_zero] at rem
  exact nu rem

/-- At the two exceptional roots, differentiate the factorization
J = (X-u)(X-v) M. A double zero of the other color forces M' to
vanish. The first two coefficients of the translated octic are then
incompatible with its constant term. -/
theorem twoOutside [CharP K 2] (u v a b m slope : K)
    (sep : u ≠ v) (first : b = (u+v)*m)
    (second : a = m+(u+v)*slope) (flat : slope = 0)
    (both : (u+v)^8+a*(u+v)^2+b*(u+v) = 0) : False := by
  rw [flat,mul_zero,add_zero] at second
  rw [first,second,show (u+v)*m*(u+v) = m*(u+v)^2 by ring,
    add_assoc,CharTwo.add_self_eq_zero,add_zero] at both
  have eq : u+v = 0 := by by_contra h; exact pow_ne_zero 8 h both
  exact sep (add_right_cancel (eq.trans (CharTwo.add_self_eq_zero v).symm))

/-- The two opposite transport identities give an endpoint numerator
times a single contraction. No pole is available at a zero of h+1. -/
theorem endpointUnit (p h d r : K[X]) (u : K) (n : K)
    (nn : n ≠ 0) (eq : p*r = C n * h * d)
    (cop : d ∣ h) (color : h.eval u ≠ 0) :
    p.eval u ≠ 0 := by
  have nd : d.eval u ≠ 0 := by
    obtain ⟨b,hb⟩ := cop
    rw [hb,eval_mul] at color
    exact left_ne_zero_of_mul color
  intro z
  have v := congrArg (fun a : K[X] => a.eval u) eq
  simp [z,nn,color,nd] at v

/-- At most half of the paired h+1 degree can occur in an unpaired
numerator. The inside pairs cost four degrees apiece. -/
theorem outsideCount (l d n a j : ℕ)
    (profile : l = 24 ∧ (d = 8 ∨ d = 16 ∨ d = 24) ∧ n ≥ 8)
    (inside : 4*(n-a) ≤ d) (out : 4*a ≤ j) (half : 2*j ≤ l)
    (even : d = 24 → 2 ∣ a) :
    d = 24 ∧ a = 2 := by
  omega

/-- The column at a non-endpoint pays at most one visit. Equality
requires a triangle with the reverse physical order. -/
theorem endpointBudget (l w x y z k : ℕ)
    (profile : (l = 16 ∧ 24 ≤ w) ∨ (l = 24 ∧ w = 28))
    (charge : x+y+z+l = 32) (off : 1 ≤ z)
    (lo : w ≤ x+l+1) (hi : w ≤ y+l+1)
    (equal : w = x+l+1 ∨ w = y+l+1 → k = 3 ∧ 2 ≤ z) :
    k = 3 ∧ z = 2 ∧ w = x+l+1 ∧ w = y+l+1 ∧ ((l = 24 ∧ w = 28 ∧ x = 3) ∨ (l = 16 ∧ w = 24 ∧ x = 7)) := by
  omega

end Char2Symplectic.Spectrum
