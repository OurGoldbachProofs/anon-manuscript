import AlgebraicLifting.Macaulay.Matrix

/-! The critical degree cannot be reduced. Affine and projective
solvability already differ for coordinate equations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.EffectiveNS

open MvPolynomial Macaulay Finset

variable {n : ℕ} {d : Fin n → ℕ} {K : Type*} [Field K]

/-- A simultaneous zero obstructs every certificate of unity. -/
theorem no_certificate_at_root {f : Fin n → Form n K} {x : Fin n → K}
    (h : ∀ i, eval x (f i) = 0) (g : Fin n → Form n K) :
    ∑ i, g i * f i ≠ 1 := by
  intro he
  have hz := congrArg (eval x) he
  simp [h] at hz

theorem powers_no_projective_zero (d : Fin n → ℕ) (x : Fin n → K) (hx : x ≠ 0) :
    ∃ i, eval x (powers d i) ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  refine ⟨i,?_⟩
  rw [powers,map_pow,eval_X]
  exact pow_ne_zero _ hi

/-- For every positive degree pattern, pure powers have no common zero at
infinity but vanish at the affine origin. This includes the linear system. -/
theorem affine_counterexample (K : Type*) [Field K] (hd : ∀ i, 0 < d i) :
    (∀ i, (powers d i : Form n K).totalDegree = d i) ∧
    (∀ x : Fin n → K, x ≠ 0 → ∃ i, eval x (homogeneousComponent (d i) (powers d i)) ≠ 0) ∧
    (∀ i, eval (0 : Fin n → K) (powers d i) = 0) ∧
    ∀ g : Fin n → Form n K, ∑ i, g i * powers d i ≠ 1 := by
  have hz (i) : eval (0 : Fin n → K) (powers d i) = 0 := by
    rw [powers,map_pow,eval_X,Pi.zero_apply,zero_pow (hd i).ne']
  refine ⟨fun i => totalDegree_X_pow i _,?_,hz,no_certificate_at_root hz⟩
  intro x hx
  obtain ⟨i,hi⟩ := powers_no_projective_zero d x hx
  exact ⟨i,by rw [homogeneousComponent_eq_self (powers_hom d i)]; exact hi⟩

/-- The missing monomial in the layer just below the critical degree. -/
def topExponent (d : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => d i - 1)

theorem critical_sharp (K : Type*) [Field K] (hd : ∀ i, 0 < d i) :
    (∀ i, (powers d i : Form n K).IsHomogeneous (d i)) ∧
    (∀ x : Fin n → K, x ≠ 0 → ∃ i, eval x (powers d i) ≠ 0) ∧
    (topExponent d).degree = critical d - 1 ∧
    monomial (topExponent d) (1 : K) ∉ Ideal.span (Set.range (powers d)) := by
  refine ⟨powers_hom d,powers_no_projective_zero d,?_,?_⟩
  · delta critical
    rw [Finsupp.degree_eq_sum,Nat.add_sub_cancel]
    rfl
  intro hm
  obtain ⟨g,hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
  have he := congrArg (fun p : Form n K => p.coeff (topExponent d)) hg
  have hz (i : Fin n) : (g i * powers d i).coeff (topExponent d) = 0 := by
    rw [powers,X_pow_eq_monomial,coeff_mul_monomial',ite_eq_right]
    rw [Finsupp.single_le_iff]
    change ¬ d i ≤ d i - 1
    have := hd i
    omega
  rw [coeff_sum, sum_eq_zero (fun i _ => hz i), coeff_monomial, ite_eq_left rfl] at he
  exact zero_ne_one he

end AlgebraicLifting.EffectiveNS
