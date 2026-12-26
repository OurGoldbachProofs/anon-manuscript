import AlgebraicLifting.MultiResV8.GridLabels

/-! The critical multiplication map and its integral maximal minors. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8

open MvPolynomial Finset MixedVolume MultiResultant Matrix

variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {d : Option ι → β → ℕ}

open scoped Classical

def remaining (i : Option ι) : ι ↪ Option ι :=
  (⟨some,Option.some_injective _⟩ : ι ↪ Option ι).trans (Equiv.swap none i).toEmbedding

omit [Fintype ι] in
theorem remaining_ne (i : Option ι) (k : ι) : remaining i k ≠ i := by
  change Equiv.swap none i (some k) ≠ i
  nth_rw 2 [← Equiv.swap_apply_left none i]
  exact (Equiv.swap none i).injective.ne (Option.some_ne_none _)

omit [Fintype ι] in
theorem remaining_range (i j : Option ι) (h : j ≠ i) : ∃ k, remaining i k = j := by
  obtain ⟨a,rfl⟩ := (Equiv.swap none i).surjective j
  cases a with
  | none => exact (h (Equiv.swap_apply_left _ _)).elim
  | some k => exact ⟨k,rfl⟩

def intersection (τ : ι → β) (d : Option ι → β → ℕ) (i : Option ι) :=
  multihomCoeff τ (d ∘ remaining i)

def critical (τ : ι → β) (d : Option ι → β → ℕ) (j : β) :=
  (∑ i, d i j) - dimB τ j

omit [Fintype β] [DecidableEq β] in
theorem sum_degree (d : Option ι → β → ℕ) (i : Option ι) (j : β) :
    (∑ k, d k j) = d i j + ∑ k, d (remaining i k) j := by
  rw [← Equiv.sum_comp (Equiv.swap none i) (fun k => d k j),Fintype.sum_option,Equiv.swap_apply_left]
  rfl

omit [Fintype β] in
theorem critical_ge (hd : ∀ i j, 0 < d i j) (i : Option ι) (j : β) :
    d i j ≤ critical τ d j := by
  have he : dimB τ j ≤ ∑ k, d (remaining i k) j := by
    apply le_trans (Fintype.card_subtype_le (fun u => τ u = j))
    simpa using sum_le_sum (s := univ) (f := fun _ => 1)
      (g := fun k => d (remaining i k) j) (fun k _ => hd _ _)
  rw [critical,sum_degree d i]
  omega

abbrev Layer (τ : ι → β) (m : β → ℕ) := Slot τ (fun _ => m) none

instance layerFinite (τ : ι → β) (m : β → ℕ) : Fintype (Layer τ m) :=
  slotsFinite τ (fun _ => m) none

abbrev Rows (τ : ι → β) (d : Option ι → β → ℕ) := Layer τ (critical τ d)
abbrev Cols (τ : ι → β) (d : Option ι → β → ℕ) :=
  Σ i, Layer τ (critical τ d - d i)

variable {R S : Type} [CommRing R] [CommRing S]

def macaulay (c : Index τ d → R) : Matrix (Rows τ d) (Cols τ d) R :=
  Matrix.of fun r z => (monomial z.2.val 1 * form c z.1).coeff r.val

theorem entries (c : Index τ d → R) (r : Rows τ d) (z : Cols τ d) :
    macaulay c r z = ∑ e : Slot τ d z.1,
      if z.2.val + e.val = r.val then c ⟨z.1,e⟩ else 0 := by
  simp only [macaulay,of_apply,form,mul_sum,monomial_mul_monomial,coeff_sum,coeff_monomial,one_mul]

theorem map_macaulay (φ : R →+* S) (c : Index τ d → R) :
    (macaulay c).map φ = macaulay (φ ∘ c) := by
  ext r z
  simp only [Matrix.map_apply,entries,map_sum,Function.comp_apply]
  refine sum_congr rfl fun e _ => ?_
  split <;> simp

def fullMinor (e : Rows τ d ↪ Cols τ d) : CoeffRing τ d :=
  ((macaulay (X : Index τ d → CoeffRing τ d)).submatrix id e).det

theorem minor_spec (e : Rows τ d ↪ Cols τ d) (c : Index τ d → R) :
    spec c (fullMinor e) = ((macaulay c).submatrix id e).det := by
  rw [fullMinor,RingHom.map_det_submatrix,map_macaulay]
  have he : spec c ∘ X = c := funext fun i => eval₂Hom_X' _ _ i
  rw [he]

def place (hd : ∀ i j, 0 < d i j) (z : Cols τ d) (e : Slot τ d z.1) : Rows τ d :=
  ⟨z.2.val + e.val,fun j => by
    rw [map_add,z.2.property,e.property]
    exact tsub_add_cancel_of_le (critical_ge hd z.1 j)⟩

theorem column_eval (hd : ∀ i j, 0 < d i j) (x : β ⊕ ι → R)
    (c : Index τ d → R) (z : Cols τ d) :
    ((fun r : Rows τ d => term (τ := τ) (d := fun _ => critical τ d) none r x) ᵥ* macaulay c) z =
      term (τ := τ) (d := fun _ => critical τ d - d z.1) none z.2 x * value c z.1 x := by
  rw [vecMul,dotProduct,value,mul_sum]
  simp only [entries,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_eq_single (place hd z e)]
  · simp only [ite_true,term,place,Finsupp.add_apply,pow_add,prod_mul_distrib]
    ring
  intro r hr
  rw [ite_eq_right (fun h => hr (Subtype.ext h.symm)),mul_zero]

theorem resultant_dvd_minor (hd : ∀ i j, 0 < d i j) (h : Meets τ d)
    (e : Rows τ d ↪ Cols τ d) : resultant τ d h ∣ fullMinor e := by
  apply (resultant_dvd h _).mp
  rw [incidence,minor_spec]
  by_contra hn
  have hz : (fun r : Rows τ d => term (τ := τ) (d := fun _ => critical τ d) none r (chart τ d)) ᵥ*
      (macaulay (generic τ d)).submatrix id e = 0 := by
    funext k
    change ((fun r : Rows τ d => term (τ := τ) (d := fun _ => critical τ d) none r (chart τ d)) ᵥ*
      macaulay (generic τ d)) (e k) = 0
    rw [column_eval hd,generic_zero,mul_zero]
  have hu := congrFun (Matrix.eq_zero_of_vecMul_eq_zero hn hz)
    (initial τ (fun _ => critical τ d) none)
  rw [term_initial _ (fun _ => rfl)] at hu
  exact one_ne_zero hu

end AlgebraicLifting.MultiResV8
