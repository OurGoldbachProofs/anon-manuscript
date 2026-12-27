import CentralSimpleAlgebrasAndCubics.CentralConjugacy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Central

/-! The double centralizer theorem for a simple subalgebra. -/

open TensorProduct Module MulOpposite Subalgebra

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] (B : Subalgebra F A)

lemma commuteAction (c : centralizer F (B : Set A)) (r : B ⊗[F] Aᵐᵒᵖ) (x : A) :
    (c : A) * bimodule B.val r x = bimodule B.val r ((c : A) * x) := by
  induction r using TensorProduct.inductionOn with
  | add r s hr hs => simp only [map_add, LinearMap.add_apply, mul_add, hr, hs]
  | tmul b a =>
    have h := (mem_centralizer_iff F).mp c.2 b.1 b.2
    simp only [bimodule_apply, Subalgebra.val_apply, ← mul_assoc, h]

/-- The commutant acts by multiplication on the left. A module endomorphism is
determined by the image of one because the full right action is also present. -/
noncomputable def centralizerEnd :
    let _ := Module.compHom A (bimodule B.val).toRingHom
    let _ := actionTower (bimodule B.val)
    centralizer F (B : Set A) ≃ₐ[F] End (B ⊗[F] Aᵐᵒᵖ) A := by
  let _ := Module.compHom A (bimodule B.val).toRingHom
  let _ := actionTower (bimodule B.val)
  let f : centralizer F (B : Set A) →ₐ[F] End (B ⊗[F] Aᵐᵒᵖ) A := {
    toFun := fun c => {
      toFun := fun x => (c : A) * x
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun r x => commuteAction B c r x }
    map_zero' := by
      ext x
      exact zero_mul x
    map_one' := by
      ext x
      exact one_mul x
    map_add' := by
      intro c d
      ext x
      exact add_mul (c : A) d x
    map_mul' := by
      intro c d
      ext x
      exact mul_assoc (c : A) d x
    commutes' := by
      intro r
      ext x
      exact (Algebra.smul_def r x).symm }
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · intro c d h
    apply Subtype.ext
    have h1 : (c : A) * 1 = (d : A) * 1 := LinearMap.congr_fun h 1
    simpa using h1
  · intro g
    have hg (a : Aᵐᵒᵖ) (b : B) (x : A) :
        g ((b : A) * x * a.unop) = (b : A) * g x * a.unop := by
      have h : g (bimodule B.val (b ⊗ₜ[F] a) x) = bimodule B.val (b ⊗ₜ[F] a) (g x) :=
        g.map_smul (b ⊗ₜ[F] a) x
      simpa only [bimodule_apply, Subalgebra.val_apply] using h
    have hright (x : A) : g x = g 1 * x := by
      simpa using hg (op x) 1 1
    have hc : g 1 ∈ centralizer F (B : Set A) := by
      refine (mem_centralizer_iff F).mpr (fun b hb => ?_)
      have h : g b = b * g 1 := by simpa using hg 1 ⟨b, hb⟩ 1
      exact h.symm.trans (hright b)
    refine ⟨⟨g 1, hc⟩, ?_⟩
    ext x
    exact (hright x).symm

variable [FiniteDimensional F A] [IsSimpleRing A] [Algebra.IsCentral F A] [IsSimpleRing B]

theorem centralizerStructure :
    IsSimpleRing (centralizer F (B : Set A)) ∧
    finrank F B * finrank F (centralizer F (B : Set A)) = finrank F A := by
  let _ := Module.compHom A (bimodule B.val).toRingHom
  let _ := actionTower (bimodule B.val)
  have := bimoduleSimple F A B
  have ⟨hs, hd⟩ := endStructure F (B ⊗[F] Aᵐᵒᵖ) A
  let e := centralizerEnd B
  refine ⟨IsSimpleRing.of_ringEquiv e.symm.toRingEquiv hs, ?_⟩
  rw [finrank_tensorProduct, ← (opLinearEquiv F (M := A)).finrank_eq, ← e.toLinearEquiv.finrank_eq,
    pow_two, mul_right_comm] at hd
  exact Nat.eq_of_mul_eq_mul_right finrank_pos hd

theorem centralizerSimple : IsSimpleRing (centralizer F (B : Set A)) :=
  (centralizerStructure B).1

theorem centralizerDimension :
    finrank F B * finrank F (centralizer F (B : Set A)) = finrank F A :=
  (centralizerStructure B).2

theorem doubleCentralizer : centralizer F (centralizer F (B : Set A) : Set A) = B := by
  let C := centralizer F (B : Set A)
  have := centralizerSimple B
  symm
  apply Subalgebra.eq_of_le_of_finrank_eq ((le_centralizer_iff B C).mpr le_rfl)
  apply Nat.eq_of_mul_eq_mul_right (show 0 < finrank F C from finrank_pos)
  rw [centralizerDimension B, mul_comm, centralizerDimension C]

end Central
end CentralSimpleAlgebrasAndCubics
