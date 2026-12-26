import Mathlib.Algebra.Module.LinearMap.Index

/-! Finite-rank defects and independence of the chosen lift. -/

noncomputable section
namespace CondensedCrown.Corona

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def regular (f : Module.End K V) : Prop :=
  FiniteDimensional K (LinearMap.ker f) ∧ FiniteDimensional K (V ⧸ LinearMap.range f)

theorem defects (f g : Module.End K V)
    (h : FiniteDimensional K (LinearMap.range (1 - g*f)))
    (k : FiniteDimensional K (LinearMap.range (1 - f*g))) : regular f := by
  constructor
  · have e : LinearMap.ker f ≤ LinearMap.range (1 - g*f) := by
      intro x hx
      refine ⟨x,?_⟩
      have hx' : f x = 0 := hx
      rw [LinearMap.sub_apply,one_apply_eq_self,mul_apply_eq_comp,hx',map_zero,sub_zero]
    exact FiniteDimensional.of_injective (Submodule.inclusion e) (Submodule.inclusion_injective e)
  let q := (LinearMap.range f).mkQ
  refine @FiniteDimensional.of_surjective _ _ _ _ _ _ _ _ (q.comp (LinearMap.range (1 - f*g)).subtype) ?_ k
  intro y
  obtain ⟨x,rfl⟩ := (LinearMap.range f).mkQ_surjective y
  refine ⟨⟨(1-f*g) x,x,rfl⟩,?_⟩
  change q ((1-f*g) x) = q x
  have he : q (f (g x)) = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨_,rfl⟩
  rw [LinearMap.sub_apply,one_apply_eq_self,mul_apply_eq_comp,map_sub,he,sub_zero]

theorem index_product {f g : Module.End K V} (hf : regular f) (hg : regular g) :
    LinearMap.index (f*g) = LinearMap.index f + LinearMap.index g := by
  obtain ⟨_,_⟩ := hf
  obtain ⟨_,_⟩ := hg
  exact LinearMap.index_comp f g

theorem index_independent {f g : Module.End K V} (hf : regular f) (hg : regular g)
    (h : FiniteDimensional K (LinearMap.range (f - g))) :
    LinearMap.index f = LinearMap.index g := by
  obtain ⟨_,_⟩ := hf
  obtain ⟨_,_⟩ := hg
  let W := LinearMap.range (f-g)
  let q := W.mkQ
  have hq : FiniteDimensional K (LinearMap.ker q) := by
    rw [show LinearMap.ker q = W from W.ker_mkQ]
    exact h
  have hr : FiniteDimensional K ((V ⧸ W) ⧸ LinearMap.range q) := by
    rw [LinearMap.range_eq_top.mpr W.mkQ_surjective]
    infer_instance
  have e : q.comp f = q.comp g := by
    ext x
    change q (f x) = q (g x)
    rw [← sub_eq_zero,← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩
  exact add_left_cancel ((LinearMap.index_comp q f).symm.trans
    ((congrArg LinearMap.index e).trans (LinearMap.index_comp q g)))

end CondensedCrown.Corona
