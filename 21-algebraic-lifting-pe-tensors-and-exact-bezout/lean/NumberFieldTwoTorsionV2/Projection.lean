import NumberFieldTwoTorsion.Minors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace NumberFieldTwoTorsionV2.Projection
open LinearMap Module

variable {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y]

/-- The two equations differ by a bijective block. -/
theorem inverse_difference (A B : X ≃ₗ[K] X)
    (h : Function.Bijective (A.toLinearMap - B.toLinearMap)) :
    Function.Bijective (A.symm.toLinearMap - B.symm.toLinearMap) := by
  have e : ⇑(A.symm.toLinearMap - B.symm.toLinearMap) =
      (fun x => -A.symm ((A.toLinearMap - B.toLinearMap) (B.symm x))) := by
    funext x
    simp [sub_eq_add_neg, add_comm]
  rw [e]
  exact (neg_bijective.comp (A.symm.bijective.comp (h.comp B.symm.bijective)))

/-- A scalar rank-one update test for the external block. -/
theorem feedback (M : Y ≃ₗ[K] Y) (R : Y →ₗ[K] X) (G : X →ₗ[K] Y)
    [FiniteDimensional K X] (h : Function.Injective (M.toLinearMap + G.comp R)) :
    Function.Bijective ((LinearMap.id : X →ₗ[K] X) + R.comp (M.symm.toLinearMap.comp G)) := by
  have hi : Function.Injective ((LinearMap.id : X →ₗ[K] X) + R.comp (M.symm.toLinearMap.comp G)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change x + R (M.symm (G x)) = 0 at hx
    have hy : M.symm (G x) = 0 := by
      apply h
      simpa [map_add] using congrArg G hx
    simpa [hy] using hx
  exact ⟨hi, (LinearMap.injective_iff_surjective).mp hi⟩

/-- If both end maps land in a fixed subspace, the left factor and the
constant term also land there. No symmetry of the ambient matrix is used. -/
theorem descend (L : Submodule K X) (C P : X →ₗ[K] X) (A B Q : X ≃ₗ[K] X)
    (h : Function.Bijective (A.toLinearMap - B.toLinearMap))
    (ha : ∀ x, C x + P (A.symm (Q x)) ∈ L)
    (hb : ∀ x, C x + P (B.symm (Q x)) ∈ L) :
    (∀ x, P x ∈ L) ∧ (∀ x, C x ∈ L) := by
  have hp : ∀ x, P x ∈ L := by
    intro x
    obtain ⟨y, rfl⟩ := (inverse_difference A B h).2 x
    obtain ⟨z, rfl⟩ := Q.surjective y
    simpa [map_sub] using L.sub_mem (ha z) (hb z)
  exact ⟨hp,fun x => by simpa using L.sub_mem (ha x) (hp (A.symm (Q x)))⟩

theorem no_fixed_line (L : Submodule K X) (hL : L ≠ ⊤)
    (C : X →ₗ[K] X) (P A B Q : X ≃ₗ[K] X)
    (h : Function.Bijective (A.toLinearMap - B.toLinearMap))
    (ha : ∀ x, C x + P (A.symm (Q x)) ∈ L)
    (hb : ∀ x, C x + P (B.symm (Q x)) ∈ L) : False := by
  have hp := (descend L C P.toLinearMap A B Q h ha hb).1
  apply hL
  rw [eq_top_iff]
  intro x _
  obtain ⟨y,rfl⟩ := P.surjective x
  exact hp y

/-- Linear saturation by a known nonzero minor. -/
theorem saturate (x : X) (g f : X →ₗ[K] K) (hg : g x ≠ 0)
    (hf : g x * f x = 0) : f x = 0 :=
  (mul_eq_zero.mp hf).resolve_left hg

end NumberFieldTwoTorsionV2.Projection
