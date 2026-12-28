module
public import QuarticDelPezzoAndKummerBrauerManin.QdpSigned

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {K V U : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

theorem transpose_image (T : V →ₗ[K] U) (y : Module.Dual K V) :
    (∀ v, T v = 0 → y v = 0) ↔ ∃ w : Module.Dual K U, ∀ v, y v = w (T v) := by
  constructor
  · intro h
    have hy : y ∈ T.dualMap.range := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact h
    obtain ⟨w,rfl⟩ := hy
    exact ⟨w,fun _ => rfl⟩
  · rintro ⟨w,h⟩ v hv
    rw [h,hv,map_zero]

theorem dual_coefficients {I : Type} [Fintype I] [DecidableEq I] (f : Module.Dual K (I → K))
    (x : I → K) : f x = ∑ i, f (Pi.single i 1) * x i := by
  have e : ∑ i, x i • (Pi.single i (1:K) : I → K) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv => lhs; rw [← e]
  simp [map_sum, mul_comm]

theorem separates (T : V →ₗ[K] U) (b : U) :
    b ∈ T.range ↔ ∀ f : Module.Dual K U, (∀ x, f (T x) = 0) → f b = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ f h
    exact h x
  · intro h
    by_contra he
    obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem he
    exact hf (h f fun x => hk (LinearMap.mem_range_self _ _))

end Qdp
