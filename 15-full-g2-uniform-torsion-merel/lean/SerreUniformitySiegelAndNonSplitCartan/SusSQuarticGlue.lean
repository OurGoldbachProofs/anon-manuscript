import SerreUniformitySiegelAndNonSplitCartan.SusSMixing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Symplectic
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem mixGraphStable (a b : K) (g : V →ₗ[K] V) :
    ∀ z ∈ (mix a b (V := V)).graph,
    ((g z.1.1, g z.1.2), (g z.2.1, g z.2.2)) ∈ (mix a b (V := V)).graph :=
  (graphStable (mix a b) (fun x => (g x.1, g x.2)) (fun x => (g x.1, g x.2))).mpr
    (fun x => (mixEquivariant a b g x).symm)

theorem mixGraphUnique [Nontrivial V] {a b c d : K}
    (h : (mix a b (V := V)).graph = (mix c d (V := V)).graph) : (a, b) = (c, d) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hab := LinearMap.congr_fun (graphInjective h) (x, 0)
  simp [mix] at hab
  exact Prod.ext (smul_left_injective K hx hab.1) (smul_left_injective K hx hab.2)

theorem mixLagrangian {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    {a b : K} (h : a ^ 2 + b ^ 2 = -1) (x : (V × V) × (V × V)) :
    (∀ y ∈ (mix a b).graph, productForm (productForm B B 1 1)
      (productForm B B 1 1) 1 1 x y = 0) ↔ x ∈ (mix a b).graph := by
  apply graphOrthogonal (f := mixEquiv a b h) _ (productPerfect hB hB isUnit_one isUnit_one)
    isUnit_one x
  apply balanceOfMultiplier (c := -1)
  · intro u v
    exact h ▸ mixMultiplier a b B u v
  · simp

end SerreUniformitySiegelAndNonSplitCartan.Symplectic
