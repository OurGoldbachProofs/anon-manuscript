module
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdf

variable {K S U W Y : Type} [Field K] [AddCommGroup S] [Module K S]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    [AddCommGroup Y] [Module K Y]

/-- The restriction on a retained kernel loses at most the rank of the
local test. This does not assume the new local classes split canonically. -/
theorem retain [FiniteDimensional K S] (r : S →ₗ[K] U) (f : S →ₗ[K] W) :
    Module.finrank K r.range ≤ Module.finrank K (LinearMap.range (r.domRestrict f.ker)) +
      Module.finrank K f.range := by
  have a := f.finrank_range_add_finrank_ker
  have b := r.finrank_range_add_finrank_ker
  have c := (r.domRestrict f.ker).finrank_range_add_finrank_ker
  have h : Module.finrank K (r.domRestrict f.ker).ker ≤ Module.finrank K r.ker := by
    let p : (r.domRestrict f.ker).ker →ₗ[K] r.ker :=
      { toFun := fun x => ⟨x.val.val,x.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact LinearMap.finrank_le_finrank_of_injective
      (show Function.Injective p from fun _ _ e =>
        Subtype.ext (Subtype.ext (congrArg (fun z : r.ker => (z : S)) e)))
  omega

/-- The visible images of retained and added classes are disjoint if a
new inertia test kills the former and distinguishes the latter. -/
theorem fresh_rank [FiniteDimensional K U] (A B D : Submodule K U) (test : U →ₗ[K] W)
    (a : A ≤ D) (b : B ≤ D) (zero : A ≤ test.ker)
    (faithful : ∀ x ∈ B, test x = 0 → x = 0) :
    Module.finrank K A + Module.finrank K B ≤ Module.finrank K D := by
  have dis : Disjoint A B := Submodule.disjoint_def.mpr fun x hx hy =>
    faithful x hy (zero hx)
  have r := Submodule.finrank_sup_add_finrank_inf_eq A B
  have bot : Module.finrank K (⊥ : Submodule K U) = 0 := Module.finrank_zero_of_subsingleton
  rw [dis.eq_bot,bot,add_zero] at r
  rw [← r]
  exact Submodule.finrank_mono (sup_le a b)

/-- A diagonal local image forces equality when the two inertia values
are fixed vectors and the restriction of the evaluations is perfect. -/
theorem diagonal {B : LinearMap.BilinForm K U} (T Y₀ : Submodule K U)
    (perfect : ∀ z ∈ T, (∀ w ∈ Y₀, B w z = 0) → z = 0)
    {x y : U} (hx : x ∈ T) (hy : y ∈ T)
    (orth : ∀ w ∈ Y₀, B w x = B w y) : x = y := by
  apply sub_eq_zero.mp
  exact perfect _ (T.sub_mem hx hy) fun w hw => by rw [map_sub,orth w hw,sub_self]

theorem from_test [FiniteDimensional K S] [FiniteDimensional K W] (f : S →ₗ[K] W) (r : S →ₗ[K] Y)
    (Z : Submodule K W) (h : ∀ x, r x = 0 → f x ∈ Z) :
    Module.finrank K f.range ≤ Module.finrank K r.range + Module.finrank K Z
    := by
  have he : (f.domRestrict r.ker).range ≤ Z := by
      rintro _ ⟨x,rfl⟩
      exact h x.val x.property
  have le := Submodule.finrank_mono he
  have := retain f r
  omega

end Qdf
