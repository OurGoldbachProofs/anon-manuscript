import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV5.Reduction

open Module

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E]

/-- The restored kernel is contained in an endpoint kernel. Inside the
old subspace only the two columns annihilated by the label may survive. -/
theorem restored_budget (old endpoint restored allowed : Submodule K E)
    (inc : restored ≤ endpoint) (survive : restored ⊓ old ≤ allowed)
    (q : Nat)
    (quotient : finrank K endpoint ≤ finrank K (endpoint ⊓ old : Submodule K E) + q) :
    finrank K restored ≤ finrank K allowed + q := by
  have bound := Submodule.finrank_mono
    (sup_le_sup_right inc old : restored ⊔ old ≤ endpoint ⊔ old)
  have sub := Submodule.finrank_mono survive
  have r := restored.finrank_sup_add_finrank_inf_eq old
  have p := endpoint.finrank_sup_add_finrank_inf_eq old
  omega

omit [FiniteDimensional K E] in
/-- In a common reduction a plane missing one of the test planes cannot
be a compulsory hit. -/
theorem transverse_test {I : Type} (Y : I → Submodule K E)
    (R : Submodule K E) (t : Nat) (small : t ≤ 1)
    (failure : ∀ i, 2 ≤ t + finrank K (Y i ⊓ R : Submodule K E)) :
    ∀ i, ¬ Disjoint (Y i) R := by
  intro i zero
  have h := failure i
  rw [disjoint_iff.mp zero,finrank_bot] at h
  omega

theorem at_most_one (P Q : Submodule K E) (hp : finrank K P = 2)
    (hq : finrank K Q = 2) (ne : P ≠ Q) :
    finrank K (P ⊓ Q : Submodule K E) ≤ 1 := by
  by_contra! h
  have left : P ⊓ Q ≤ P := inf_le_left
  have right : P ⊓ Q ≤ Q := inf_le_right
  have bound := Submodule.finrank_mono left
  have eqL := Submodule.eq_of_le_of_finrank_eq left (by omega)
  have eqR := Submodule.eq_of_le_of_finrank_eq right (by omega)
  exact ne (eqL.symm.trans eqR)

omit [FiniteDimensional K E] in
/-- Equal coordinates in a symplectic direct sum with a common first
plane force the same second component. -/
theorem shared_component (P A B L : Submodule K E)
    (inA : A ≤ L) (inB : B ≤ L) (apart : Disjoint P L)
    (eq : P ⊔ A = P ⊔ B) : A = B := by
  have split (C : Submodule K E) (inc : C ≤ L) : (P ⊔ C) ⊓ L = C := by
    refine le_antisymm ?_ (le_inf le_sup_right inc)
    rintro x ⟨hx,hL⟩
    obtain ⟨p,hp,c,hc,rfl⟩ := Submodule.mem_sup.mp hx
    have h : p ∈ L := by simpa using L.sub_mem hL (inc hc)
    have z : p ∈ (⊥ : Submodule K E) := disjoint_iff.mp apart ▸
      (show p ∈ P ⊓ L from ⟨hp,h⟩)
    have hp0 : p = 0 := by simpa using z
    rw [hp0,zero_add]
    exact hc
  calc
    A = (P ⊔ A) ⊓ L := (split A inA).symm
    _ = (P ⊔ B) ⊓ L := by rw [eq]
    _ = B := split B inB

end NumberFieldTwoTorsionV5.Reduction
