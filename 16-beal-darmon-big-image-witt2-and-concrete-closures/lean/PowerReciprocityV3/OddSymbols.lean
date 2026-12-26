import PowerReciprocityV3.OddHilbert

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 16000

namespace OddHilbert

/-- Rescaling by rational factors improves the congruence by a factor of α - 2. -/
theorem comparison {K : Type*} [CommRing K] (x y u v α : K) :
    (x - α*y)*(u - 2*v) - (u - α*v)*(x - 2*y) = (x*v-y*u)*(α-2) := by ring

/-- Algebraic part of the local orthogonality argument. Use the convention
that the first slot acts by reciprocity and the second carries the radical.
The pth root w is supplied by a strict valuation inequality. -/
theorem steinberg {K A : Type*} [Field K] [AddCommGroup A] {p : ℕ}
    (pair : K → K → A)
    (left : ∀ x y z : K, x ≠ 0 → y ≠ 0 → z ≠ 0 → pair (x*y) z = pair x z + pair y z)
    (right : ∀ x y z : K, x ≠ 0 → y ≠ 0 → z ≠ 0 → pair x (y*z) = pair x y + pair x z)
    (st : ∀ x : K, x ≠ 0 → 1-x ≠ 0 → pair x (1-x) = 0)
    (kill : ∀ x y : K, x ≠ 0 → y ≠ 0 → pair x (y^p) = 0)
    {a b w : K} (ha : a ≠ 0) (hua : 1+a ≠ 0) (hub : 1+b ≠ 0)
    (hw : w ≠ 0) (h : 1+a+a*b = (1+a)*w^p) : pair (1+b) (1+a) = 0 := by
  have h1 : 1 - (-a)*(1+b) = (1+a)*w^p := by rw [← h]; ring
  have hx := mul_ne_zero (neg_ne_zero.mpr ha) hub
  have h2 : 1 - (-a)*(1+b) ≠ 0 := by rw [h1]; exact mul_ne_zero hua (pow_ne_zero _ hw)
  have h3 := st _ hx h2
  have h4 := st (-a) (neg_ne_zero.mpr ha) (by rwa [sub_neg_eq_add])
  rw [sub_neg_eq_add] at h4
  rw [h1, right _ _ _ hx hua (pow_ne_zero _ hw), kill _ _ hx hw, add_zero,
    left _ _ _ (neg_ne_zero.mpr ha) hub hua, h4, zero_add] at h3
  exact h3

def twisted (p d : ℕ) (v : List ℕ) : ℕ :=
  ((indices p).map fun j => inverseIndex p j * atCoeff v ((j+d)%p)).sum % p

/-- A split prime and the two evaluations before and after a translation
of the chosen root. The unequal evaluations witness the commutator test. -/
abbrev witness (p q t ζ r s : ℕ) (v : List ℕ) : Prop :=
  q.Prime ∧ p.Prime ∧ p ∣ q-1 ∧ t^p % q = 2 ∧ ζ^p % q = 1 ∧ ζ%q ≠ 1 ∧
    v.length = p ∧ (∀ j ∈ List.range p,
      (q+1-(t*ζ^j)%q)^((q-1)/p) % q = ζ^(atCoeff v j) % q) ∧
    indicesOK p ∧ twisted p 0 v = r ∧ twisted p 1 v = s ∧ r ≠ s

#print axioms comparison
#print axioms steinberg

theorem auxiliary7 : witness 7 631 196 21 1 4 [4, 1, 5, 1, 2, 0, 1] := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

#print axioms auxiliary7

theorem auxiliary19 : witness 19 1103 37 17 8 7 [12, 13, 8, 11, 17, 0, 6, 6, 6, 14, 5, 16, 5, 12, 6, 12, 12, 16, 13] := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

#print axioms auxiliary19

theorem auxiliary23 : witness 23 5153 514 74 7 4 [16, 14, 2, 13, 15, 8, 5, 5, 10, 13, 2, 13, 3, 20, 17, 2, 8, 12, 15, 0, 22, 11, 4] := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

#print axioms auxiliary23

end OddHilbert
