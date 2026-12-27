import SerreUniformitySiegelAndNonSplitCartan.SusSProduct
import SerreUniformitySiegelAndNonSplitCartan.SusSGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Symplectic
variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

theorem descentRequiresRadical {B : LinearMap.BilinForm R V} (hB : B.Nondegenerate)
    {U : Submodule R V} (D : LinearMap.BilinForm R (V ⧸ U))
    (h : ∀ x y, D (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y) :
    U = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  apply hB.1
  intro y
  rw [← h, (Submodule.Quotient.mk_eq_zero U).mpr hx, map_zero]
  rfl

/-- A nonzero Lagrangian kills the possibility of direct descent of the original form. -/
theorem noGraphDescent [Nontrivial V] {B : LinearMap.BilinForm R V}
    {C : LinearMap.BilinForm R W}
    (hB : B.Nondegenerate) (hC : C.Nondegenerate) {a b : R} (ha : IsUnit a) (hb : IsUnit b)
    (f : V →ₗ[R] W) :
    ¬ ∃ D : LinearMap.BilinForm R ((V × W) ⧸ f.graph),
      ∀ x y, D (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = productForm B C a b x y := by
  rintro ⟨D, hD⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have he := descentRequiresRadical (productPerfect hB hC ha hb) D hD
  have hx' : (x, f x) ∈ f.graph := (f.mem_graph_iff _).2 rfl
  rw [he, Submodule.mem_bot] at hx'
  exact hx (congrArg Prod.fst hx')

end SerreUniformitySiegelAndNonSplitCartan.Symplectic
