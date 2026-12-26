import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.IndependentSlices

open Module LinearMap

variable {k X Y Z W E : Type} [Field k]
  [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W] [AddCommGroup E]
  [Module k Y] [Module k Z] [Module k W] [Module k E]

theorem second_image
    (M : X → Y →ₗ[k] E) (P : X → E →ₗ[k] Z)
    (N : W → E →ₗ[k] Z) (Q : Y → W →ₗ[k] E)
    (tensor : ∀ x y w, P x (Q y w) = N w (M x y))
    (x : X) (y : Y) (h : M x y = 0) :
    range (Q y) ≤ ker (P x) := by
  rintro _ ⟨w, rfl⟩
  rw [mem_ker, tensor, h, map_zero]

variable [Module.Finite k E]

theorem slice_bound
    (A : Y →ₗ[k] E) (B : E →ₗ[k] Z) (C : W →ₗ[k] E)
    (hi : range C ≤ ker B)
    (ho : finrank k (range A) ≤ finrank k (range B)) :
    finrank k (range A) + finrank k (range C) +
      (finrank k (range B) - finrank k (range A)) ≤ finrank k E := by
  have hc := Submodule.finrank_mono hi
  have hb := B.finrank_range_add_finrank_ker
  omega

theorem fibre_dimension [Module.Finite k Y] [Module.Finite k W]
    (M : X → Y →ₗ[k] E) (P : X → E →ₗ[k] Z)
    (N : W → E →ₗ[k] Z) (Q : Y → W →ₗ[k] E)
    (tensor : ∀ x y w, P x (Q y w) = N w (M x y))
    (x : X) (y : Y) (h : M x y = 0)
    (ho : finrank k (range (M x)) ≤ finrank k (range (P x))) :
    finrank k Y + finrank k W +
      (finrank k (range (P x)) - finrank k (range (M x))) ≤
    finrank k (ker (M x)) + finrank k (ker (Q y)) + finrank k E := by
  have hs := slice_bound (M x) (P x) (Q y) (second_image M P N Q tensor x y h) ho
  have hm := (M x).finrank_range_add_finrank_ker
  have hq := (Q y).finrank_range_add_finrank_ker
  omega

theorem graph_dimension (n total fibre graphDim l gap m : ℕ)
    (hf : total + gap ≤ fibre + l)
    (hg : n + fibre ≤ graphDim + total)
    (hd : graphDim + m ≤ n) : m + gap ≤ l := by
  omega

theorem vanishing_derivative {ι : Type} [Fintype ι] (P Q dP dQ : ι → k)
    (hp : ∀ i, P i = 0) (hq : ∀ i, Q i = 0) :
    ∑ i, (dP i * Q i + P i * dQ i) = 0 := by
  simp [hp, hq]

end TensorRigidity.IndependentSlices
