import LabuteMildnessAndTameGaloisSystems.LmtKernelProjection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B F : Type} [Field F]

theorem attach_missing (L : CrossData A B F) (hv : Visible L)
    (v : A → F) (hm : ∀ y, ¬ Balance L v y) : Rigid (attachColumn L 1 v) := by
  intro x y h
  have hx (i : A) : x i = v i * y none := (one_mul _).symm.trans (h i none)
  have b : Balance L x (fun j => y (some j)) := fun i j => h i (some j)
  have hn : y none = 0 := by
    by_contra hne
    have t := balance_scale b (y none)⁻¹
    have f : (fun i => x i * (y none)⁻¹) = v := by
      funext i
      rw [hx,mul_assoc,mul_inv_cancel₀ hne,mul_one]
    rw [f] at t
    exact hm _ t
  have h0 : x = 0 := funext fun i => by rw [hx, hn,mul_zero]; rfl
  rw [h0] at b
  refine ⟨h0,funext ?_⟩
  rintro (_|j)
  · exact hn
  · exact congrFun (hv _ b) j

theorem sharp_column (L : CrossData A B F) :
    (∃ u v, Rigid (attachColumn L u v)) ↔ Visible L ∧ Omitted L := by
  constructor
  · rintro ⟨u,v,h⟩
    exact ⟨visible_of_attach L u v h,omitted_of_attach L u v h⟩
  · rintro ⟨h,v,k⟩
    exact ⟨1,v,attach_missing L h v k⟩

end LabuteMildnessAndTameGaloisSystems

end
