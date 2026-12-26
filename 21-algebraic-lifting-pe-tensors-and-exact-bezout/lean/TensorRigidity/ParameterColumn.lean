import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.ParameterColumn

open Module

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]

theorem one_extra (W C : Submodule k V) (y : V) (hw : W ≤ C)
    (hy : y ∈ C) (ho : y ∉ W) (hs : finrank k C ≤ finrank k W + 1) :
    C = W ⊔ Submodule.span k {y} := by
  have hb : W ⊔ Submodule.span k {y} ≤ C :=
    sup_le hw (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy))
  have hlt : W < W ⊔ Submodule.span k {y} := by
    refine lt_of_le_not_ge le_sup_left (fun h => ho ?_)
    have incl : Submodule.span k {y} ≤ W ⊔ Submodule.span k {y} := le_sup_right
    exact h (incl (Submodule.subset_span (Set.mem_singleton y)))
  have hd := Submodule.finrank_lt_finrank_of_lt hlt
  exact (Submodule.eq_of_le_of_finrank_le hb (by omega)).symm

theorem intersection (D F H : Submodule k V) (a : H ≤ D) (b : H ≤ F)
    (e : finrank k D = finrank k H + 1) (h : ¬ D ≤ F) : D ⊓ F = H := by
  have hs : D ⊓ F < D := lt_of_le_not_ge inf_le_left (fun g => h (g.trans inf_le_right))
  have hd := Submodule.finrank_lt_finrank_of_lt hs
  exact (Submodule.eq_of_le_of_finrank_le (le_inf a b) (by omega)).symm

omit [Module.Finite k V] in
/-- An increasing sequence of rational spaces cannot escape the intersection
if each step sends its subspaces into D and the conjugate of D is F. -/
theorem descent (D F H : Submodule k V) (S : ℕ → Submodule k V)
    (h : D ⊓ F = H) (base : S 0 ≤ D)
    (stable : ∀ i, S i ≤ D → S i ≤ F)
    (step : ∀ i, S i ≤ H → S (i+1) ≤ D) : ∀ i, S i ≤ H := by
  intro i
  induction i with
  | zero => exact h ▸ (le_inf base (stable 0 base) : S 0 ≤ D ⊓ F)
  | succ i ih =>
    have hd := step i ih
    exact h ▸ (le_inf hd (stable (i+1) hd) : S (i+1) ≤ D ⊓ F)

theorem high_rank (q d s : ℕ) (field : (q = 2 ∧ 4 ≤ d) ∨ (q = 3 ∧ 3 ≤ d))
    (bad : 2*d ≤ s+2 ∨ (q = 2 ∧ 6 ≤ s) ∨ (q = 3 ∧ 4 ≤ s)) :
    2 < s ∧ q*s ≤ (q^2-1)*(s-2) := by
  rcases field with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
  · change 2 < s ∧ 2*s ≤ 3*(s-2)
    omega
  · change 2 < s ∧ 3*s ≤ 8*(s-2)
    omega

end TensorRigidity.ParameterColumn
