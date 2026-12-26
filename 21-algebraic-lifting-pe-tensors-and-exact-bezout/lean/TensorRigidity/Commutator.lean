import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Descent
open Module Finset
open scoped Classical

variable {I k M : Type} [Fintype I] [Field k] [Field M] [Algebra k M]

def evaluate (k : Type) [Field k] [Algebra k M] (t : I → M) :
    Derivation k M M →ₗ[M] (I → M) where
  toFun D i := D (t i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem differentiate_relation (t b : I → M)
    (h : ∀ D : Derivation k M M, ∑ i, b i * D (t i) = 0)
    (δ D : Derivation k M M) (ht : ∀ i, δ (t i) = 0) :
    ∑ i, δ (b i) * D (t i) = 0 := by
  have h1 := h ⁅δ,D⁆
  simp only [Derivation.commutator_apply, ht, map_zero, sub_zero] at h1
  have h2 := congrArg δ (h D)
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib,
    h1, zero_add, map_zero] at h2
  simpa only [mul_comm] using h2

/-- Pad the independent parameters to a p-basis and the normalized
coefficient vector with zeros. Evaluation on t together with b detects
all derivations. A putative relation puts one vector too many in the
annihilator of the evaluation image. -/
theorem normalized_obstruction [FiniteDimensional M (Derivation k M M)]
    (t b : I → M) (j : I) (hj : b j = 1)
    (dim : finrank M (Derivation k M M) = Fintype.card I)
    (detect : ∀ δ : Derivation k M M, (∀ i, δ (t i) = 0) → (∀ i, δ (b i) = 0) → δ = 0)
    (h : ∀ D : Derivation k M M, ∑ i, b i * D (t i) = 0) : False := by
  let f := evaluate k t
  let g : (LinearMap.ker f × M) →ₗ[M] (I → M) := {
    toFun z := fun i => z.1.val (b i) + z.2 * b i
    map_add' x y := by
      funext i
      change x.1.val (b i) + y.1.val (b i) + (x.2+y.2) * b i =
        (x.1.val (b i) + x.2*b i) + (y.1.val (b i) + y.2*b i)
      ring
    map_smul' c z := by
      funext i
      change c * z.1.val (b i) + (c*z.2) * b i = c * (z.1.val (b i) + z.2 * b i)
      ring }
  have gi : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨δ,c⟩ he
    have hc : c = 0 := by
      have e := congrFun he j
      change δ.val (b j) + c*b j = 0 at e
      simpa only [hj, Derivation.map_one_eq_zero, mul_one, zero_add] using e
    subst c
    refine Prod.ext (Subtype.ext (detect δ.val (fun i => congrFun δ.property i) ?_)) rfl
    intro i
    have e := congrFun he i
    change δ.val (b i) + 0*b i = 0 at e
    simpa only [zero_mul,add_zero] using e
  let G := (dotProductEquiv M I).toLinearMap.comp g
  have hi : Function.Injective G := (dotProductEquiv M I).injective.comp gi
  have sub : LinearMap.range G ≤ (LinearMap.range f).dualAnnihilator := by
    rintro _ ⟨⟨δ,c⟩,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨D,rfl⟩
    change ∑ i, (δ.val (b i) + c*b i) * D (t i) = 0
    have he := differentiate_relation t b h δ.val D (fun i => congrFun δ.property i)
    simp only [add_mul, mul_assoc, sum_add_distrib, he, ← mul_sum, h, mul_zero, add_zero]
  have hle := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj hi, Module.finrank_prod, Module.finrank_self] at hle
  have hl := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range f)
  rw [Module.finrank_pi] at hl
  have he := f.finrank_range_add_finrank_ker
  omega

end TensorRigidity.Descent
