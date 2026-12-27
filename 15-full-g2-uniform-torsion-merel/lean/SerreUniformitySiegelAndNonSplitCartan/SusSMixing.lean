import SerreUniformitySiegelAndNonSplitCartan.SusSLagrangian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Symplectic
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A multiplicity-space action commuting with every diagonal linear action. -/
def mix (a b : K) : V × V →ₗ[K] V × V where
  toFun x := (a • x.1 + b • x.2, a • x.2 - b • x.1)
  map_add' := by intros; ext <;> simp [smul_add] <;> abel
  map_smul' := by intros; ext <;> simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd] <;> module

theorem mixEquivariant (a b : K) (g : V →ₗ[K] V) (x : V × V) :
    mix a b (g x.1, g x.2) = (g (mix a b x).1, g (mix a b x).2) := by
  simp [mix]

theorem mixMultiplier (a b : K) (B : LinearMap.BilinForm K V) (x y : V × V) :
    productForm B B 1 1 (mix a b x) (mix a b y) =
      (a ^ 2 + b ^ 2) * productForm B B 1 1 x y := by
  simp [mix, productForm]
  ring

theorem mixInverse (a b : K) (h : a ^ 2 + b ^ 2 = -1) (x : V × V) :
    mix (-a) b (mix a b x) = x := by
  calc
    _ = -(a ^ 2 + b ^ 2) • x := by
      ext <;> simp only [mix, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd] <;>
        module
    _ = x := by rw [h, neg_neg, one_smul]

def mixEquiv (a b : K) (h : a ^ 2 + b ^ 2 = -1) : (V × V) ≃ₗ[K] (V × V) :=
  { mix a b with
    invFun := mix (-a) b
    left_inv := mixInverse a b h
    right_inv := by
      intro x
      simpa using mixInverse (-a) b (by simpa using h) x }

end SerreUniformitySiegelAndNonSplitCartan.Symplectic
