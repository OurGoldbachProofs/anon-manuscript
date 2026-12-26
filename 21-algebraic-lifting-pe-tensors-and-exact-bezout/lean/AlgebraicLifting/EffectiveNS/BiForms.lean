import AlgebraicLifting.ProjectiveEq.Classical

/-! Rectangular coefficient tables and the two-curve intersection number. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.EffectiveNS.Biprojective

open MvPolynomial Finset MixedVolume Projective ProjectiveEq

abbrev Degrees := Fin 3 → Fin 2 → ℕ
abbrev Coord := Fin 2 ⊕ Fin 2
abbrev Slot (d : Degrees) (i : Fin 3) := Fin (d i 0 + 1) × Fin (d i 1 + 1)
abbrev Index (d : Degrees) := Σ i, Slot d i
abbrev CoeffRing (d : Degrees) := MvPolynomial (Index d) ℤ

variable {d : Degrees} {K R S : Type} [Field K] [CommRing R] [CommRing S]

def term (d : Degrees) (i : Fin 3) (e : Slot d i) (x : Coord → R) : R :=
  x (.inl 0) ^ (d i 0 - e.1.val) * x (.inr 0) ^ e.1.val *
    x (.inl 1) ^ (d i 1 - e.2.val) * x (.inr 1) ^ e.2.val

def value (c : Index d → R) (i : Fin 3) (x : Coord → R) : R :=
  ∑ e : Slot d i, c ⟨i,e⟩ * term d i e x

def form (c : Index d → R) (i : Fin 3) : MvPolynomial Coord R :=
  value (C ∘ c) i X

def Admissible (x : Coord → R) : Prop :=
  ∀ j, ∃ i, Sum.elim id id i = j ∧ x i ≠ 0

theorem map_term (φ : R →+* S) (i : Fin 3) (e : Slot d i) (x : Coord → R) :
    φ (term d i e x) = term d i e (φ ∘ x) := by simp [term]

theorem map_value (φ : R →+* S) (c : Index d → R) (i : Fin 3) (x : Coord → R) :
    φ (value c i x) = value (φ ∘ c) i (φ ∘ x) := by simp [value,map_term]

theorem eval_form (c : Index d → R) (i : Fin 3) (x : Coord → R) :
    eval x (form c i) = value c i x := by simp [form,value,term]

theorem aeval_form [Algebra K R] (c : Index d → K) (i : Fin 3) (x : Coord → R) :
    aeval x (form c i) = value (algebraMap K R ∘ c) i x := by simp [form,value,term]

theorem homogeneous (c : Index d → K) (i : Fin 3) :
    BlockHomogeneous (Sum.elim id id) (d i) (form c i) := by
  intro j
  let w := blockWeight (Sum.elim (id : Fin 2 → Fin 2) id) j
  apply IsWeightedHomogeneous.sum
  intro e _
  apply IsWeightedHomogeneous.C_mul
  have hx := isWeightedHomogeneous_X K w
  have h := ((((hx (.inl 0)).pow (d i 0 - e.1.val)).mul
    ((hx (.inr 0)).pow e.1.val)).mul ((hx (.inl 1)).pow (d i 1 - e.2.val))).mul
      ((hx (.inr 1)).pow e.2.val)
  unfold term
  convert h using 1
  fin_cases j <;> simp [w,blockWeight, Nat.sub_add_cancel (Nat.le_of_lt_succ e.1.isLt),
    Nat.sub_add_cancel (Nat.le_of_lt_succ e.2.isLt)]

def pair (c : Index d → K) (i : Fin 2) := form c i.castSucc

theorem pair_homogeneous (c : Index d → K) (i : Fin 2) :
    BlockHomogeneous (Sum.elim id id) (d i.castSucc) (pair c i) :=
  homogeneous c _

theorem pair_length [IsAlgClosed K] (c : Index d → K) (h : Finite (ZeroLocus id (pair c)))
    (Z : Finset (IsolatedPoint id (pair c))) (hZ : ∀ p, p ∈ Z) :
    ∑ p ∈ Z, pointLength (pair_homogeneous c) p = d 0 0 * d 1 1 + d 0 1 * d 1 0 :=
  biprojective_bezout_eq (pair_homogeneous c) h Z hZ

/-- Positive intersection number forces a common point, even for a pair with a
common component. -/
theorem pair_meets [IsAlgClosed K] (c : Index d → K)
    (hd : 0 < d 0 0 * d 1 1 + d 0 1 * d 1 0) :
    ∃ x : Coord → K, Admissible x ∧ ∀ i : Fin 2, value c i.castSucc x = 0 := by
  by_contra h
  have hn (x) (hx : IsProjectiveZero id (pair c) x) : False :=
    h ⟨x,hx.1,fun i => (eval_form c i.castSucc x).symm.trans (hx.2 i)⟩
  let : IsEmpty (ZeroLocus id (pair c)) := ⟨fun p => hn _ p.out.property⟩
  have hz := pair_length c inferInstance ∅ fun p =>
    (hn _ (zero_of_isolated (pair_homogeneous c) p.out.property)).elim
  rw [sum_empty] at hz
  exact hd.ne hz

end AlgebraicLifting.EffectiveNS.Biprojective
