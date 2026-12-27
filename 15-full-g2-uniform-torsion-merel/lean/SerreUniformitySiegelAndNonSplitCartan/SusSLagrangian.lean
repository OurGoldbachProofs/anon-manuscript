import SerreUniformitySiegelAndNonSplitCartan.SusSGraph
import SerreUniformitySiegelAndNonSplitCartan.SusSProduct
import SerreUniformitySiegelAndNonSplitCartan.SusSBalanced

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Symplectic
variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

variable {B : LinearMap.BilinForm R V} {C : LinearMap.BilinForm R W} {a b : R}
  {f : V ≃ₗ[R] W}

theorem graphIsotropic (h : balanced B C a b f.toLinearMap) (x y : V × W)
    (hx : x ∈ f.toLinearMap.graph) (hy : y ∈ f.toLinearMap.graph) :
    productForm B C a b x y = 0 := by
  rw [LinearMap.mem_graph_iff] at hx hy
  rw [productForm, LinearMap.mk₂_apply, hx, hy]
  exact h x.1 y.1

/-- Over every commutative ring, the graph is its own orthogonal space. -/
theorem graphOrthogonal (h : balanced B C a b f.toLinearMap)
    (hC : C.Nondegenerate) (hb : IsUnit b) (z : V × W) :
    (∀ y ∈ f.toLinearMap.graph, productForm B C a b z y = 0) ↔ z ∈ f.toLinearMap.graph := by
  constructor
  · intro hz
    rw [LinearMap.mem_graph_iff, ← sub_eq_zero]
    apply hC.1
    intro w
    obtain ⟨x, rfl⟩ := f.surjective w
    have hz' := hz (x, f x) ((LinearMap.mem_graph_iff _ _).2 rfl)
    change a * B z.1 x + b * C z.2 (f x) = 0 at hz'
    have hf : a * B z.1 x + b * C (f z.1) (f x) = 0 := h z.1 x
    apply hb.mul_left_cancel
    change b * C (z.2 - f z.1) (f x) = b * 0
    rw [map_sub, LinearMap.sub_apply, mul_sub, mul_zero]
    exact sub_eq_zero.mpr (add_left_cancel (hz'.trans hf.symm))
  · exact fun hz y hy => graphIsotropic h z y hz hy

theorem graphMaximal (h : balanced B C a b f.toLinearMap)
    (hC : C.Nondegenerate) (hb : IsUnit b) (U : Submodule R (V × W))
    (hle : f.toLinearMap.graph ≤ U) (hi : ∀ x ∈ U, ∀ y ∈ U, productForm B C a b x y = 0) :
    U = f.toLinearMap.graph := by
  exact le_antisymm (fun x hx => (graphOrthogonal h hC hb x).1
    (fun y hy => hi x hx y (hle hy))) hle

end SerreUniformitySiegelAndNonSplitCartan.Symplectic
