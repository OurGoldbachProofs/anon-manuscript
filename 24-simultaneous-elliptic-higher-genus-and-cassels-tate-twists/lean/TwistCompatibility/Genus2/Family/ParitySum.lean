import TwistCompatibility.Genus2.Family.ParitySupport
import TwistCompatibility.Genus2.Family.ParityImage
import TwistCompatibility.Genus2.Family.ParityReciprocity

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH.Comparison
open Module Submodule LinearMap
local notation "𝔹" => ZMod 2
variable (d : ℤ) (S : Finset ℕ)

def component (x : ↥S → 𝔹) (p : ↥S) := ∑ j : ↥S, x j • column p.val j.val

theorem scalar_cancel (h₀ : 0 ∈ S) (h₂ : 2 ∈ S) (hs : ∀ p ∈ S, p = 0 ∨ p.Prime)
    (x y : ↥S → 𝔹) :
    (∑ p, scalarForm (placesAt d S p) (component S x p) (component S y p)) = 0 := by
  have hh (i j : ↥S) :
      ∑ p, scalarForm (placesAt d S p) (column p.val i.val) (column p.val j.val) = 0 :=
    reciprocity d S h₀ h₂ hs i j
  simp only [component,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.mul_sum,← Finset.mul_sum,hh,mul_zero,mul_zero]

theorem unit_component (j p : ↥S) :
    component S (Pi.single j 1) p = column p.val j.val := by
  simp [component,Pi.single_apply,ite_smul]

theorem readout_component (x : Restricted ↥S × Restricted ↥S) (a : Fin 4) (p : ↥S) :
    readout (placesAt d S p) (imageMap d S x p) a =
      component S (fun j => sourceBasis (x.1 j,x.2 j) a) p :=
  readout_image d S x p a

theorem generator_component (j : ℕ) (hj : j ∈ [0,2,3,5,61]) (hh : j ∈ S) (p : ↥S) :
    generator (placesAt d S p) j = component S (Pi.single ⟨j,hh⟩ 1) p := by
  rw [unit_component]
  exact generator_eq d hj

theorem cast_form (w : Place) (x y : Scalar) : hilb w x y = scalarForm w x y := rfl

/-- The two linear corrections come from the global scalars −1 and −2·3·5·61.
The quadratic cross terms and each correction sum to zero separately. -/
theorem image_quad (h : ∀ p ∈ [0,2,3,5,61], p ∈ S) (hs : ∀ p ∈ S, p = 0 ∨ p.Prime) :
    ∀ x ∈ LinearMap.range (imageMap d S), totalForm (placesAt d S) x = 0 := by
  rintro _ ⟨x,rfl⟩
  have m (j : ℕ) (hj : j ∈ [0,2,3,5,61]) := generator_component d S j hj (h j hj)
  have hcancel := scalar_cancel d S (h _ (by decide)) (h _ (by decide)) hs
  simp only [totalForm,quad,correction,cast_form,readout_component,
    m 0 (by decide),m 2 (by decide),m 3 (by decide),m 5 (by decide),m 61 (by decide),
    map_add,Finset.sum_add_distrib,hcancel,add_zero]

end TwistCompatibility.Genus2.Curves.CurveH.Comparison
