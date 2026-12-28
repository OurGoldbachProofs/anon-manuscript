module
public import QuarticDelPezzoTwoGroupClosure.QdtRadical
public import QuarticDelPezzoTwoGroupClosure.QdtLocal
public import QuarticDelPezzoTwoGroupClosure.QdtPinned

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdt

variable {I : Type} [DecidableEq I] [Fintype I]

/-- Any independent family of row differences admits a full set
of independent representatives, one of two choices per row. -/
theorem choose_rows (A L : Matrix I I Bit) (base : L.det ≠ 0) (U : Finset I) :
    ∃ N : Matrix I I Bit, N.det ≠ 0 ∧
      (∀ i ∈ U, N i = A i ∨ N i = A i + L i) ∧
      (∀ i ∉ U, N i = L i) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨L,base,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨N,d,e,w⟩ := ih
    have ok : ∃ v, (v = A i ∨ v = A i + L i) ∧ (N.updateRow i v).det ≠ 0 := by
      by_cases h : (N.updateRow i (A i)).det = 0
      · refine ⟨_,Or.inr rfl,?_⟩
        rw [Matrix.det_updateRow_add,h,zero_add,← w i hi,Matrix.updateRow_eq_self]
        exact d
      exact ⟨_,Or.inl rfl,h⟩
    obtain ⟨v,h,k⟩ := ok
    refine ⟨_,k,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|a
      · rwa [Matrix.updateRow_self]
      rw [Matrix.updateRow_ne (show j ≠ i from fun q => hi (q ▸ a))]
      exact e j a
    intro j hj
    simp only [Finset.mem_insert,not_or] at hj
    rw [Matrix.updateRow_ne hj.1]
    exact w _ hj.2

theorem inertia_diagonal (A : Matrix I I Bit) :
    ∃ N : Matrix I I Bit, N.det ≠ 0 ∧ ∀ i j, i ≠ j → N i j = A i j := by
  obtain ⟨N,h,k,_⟩ := choose_rows A 1 (by simp) Finset.univ
  refine ⟨N,h,fun i j ne => ?_⟩
  rcases k i (Finset.mem_univ _) with e|e
  · rw [e]
  · rw [e, Pi.add_apply,Matrix.one_apply,ite_eq_right ne,add_zero]

variable {V : Type} [AddCommGroup V] [Module Bit V]

def oneChange (B : LinearMap.BilinForm Bit V) (u : V →ₗ[Bit] Bit) :
    LinearMap.BilinForm Bit V := B + u.smulRight u

theorem oneChange_kernel (B : LinearMap.BilinForm Bit V) (u : V →ₗ[Bit] Bit)
    (sym : ∀ x y, B x y = B y x) (x : V) (hx : x ∈ B.ker) (hit : u x ≠ 0) :
    (oneChange B u).ker = cut B.ker u := by
  ext y
  have eq : oneChange B u y = B y + u y • u := rfl
  constructor
  · intro h
    have e := LinearMap.mem_ker.mp h
    rw [eq] at e
    have z := LinearMap.congr_fun e x
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,sym y x,
      LinearMap.mem_ker.mp hx,LinearMap.zero_apply,zero_add] at z
    have k := (mul_eq_zero.mp z).resolve_right hit
    rw [k,zero_smul,add_zero] at e
    exact ⟨e,k⟩
  · rintro ⟨b,c⟩
    apply LinearMap.mem_ker.mpr
    rw [eq,LinearMap.mem_ker.mp b,LinearMap.mem_ker.mp c,zero_smul,zero_add]

theorem marked_cut [FiniteDimensional Bit V] (Y Z : Submodule Bit V)
    (old now a b r : ℕ) (balance : old+b = now+a)
    (total : a+b ≤ 2*r + Module.finrank Bit ↥(Y ⊓ Z))
    (detect : Module.finrank Bit Y + Module.finrank Bit Z ≤ a)
    (enough : 2*r < Module.finrank Bit Y + Module.finrank Bit Z +
        Module.finrank Bit ↥(Y ⊔ Z)) :
    now < old ∧ now + (Module.finrank Bit Y + Module.finrank Bit Z +
        Module.finrank Bit ↥(Y ⊔ Z) - 2*r) ≤ old := by
  have := Submodule.finrank_sup_add_finrank_inf_eq Y Z
  omega

theorem exact_one (t old now a b : ℕ) (balance : old+b = now+a)
    (total : a+b ≤ 2*t+1) (detected : t+1 ≤ a) (new_inertia : t ≤ b) :
    a = t+1 ∧ b = t ∧ now+1 = old := by omega

end Qdt
