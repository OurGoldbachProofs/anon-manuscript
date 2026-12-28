import LabuteMildnessAndTameGaloisSystems.LmtColumnExtension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B F : Type} [Field F]

theorem omitted_of_attach (L : CrossData A B F) (u v : A → F)
    (h : Rigid (attachColumn L u v)) : Omitted L := by
  classical
  by_contra hn
  have surj (x : A → F) : ∃ y, Balance L x y := by
    by_contra t
    exact hn ⟨x,fun y hy => t ⟨y,hy⟩⟩
  have nz (i : A) : u i ≠ 0 := by
    intro hu
    let x : A → F := fun j => if j = i then 1 else 0
    obtain ⟨y,hy⟩ := surj x
    have z := (h x _ ((attached_equations L u v x y 0).mpr ⟨hy,by
      intro j
      by_cases e : j = i <;> simp [x,e,hu]⟩)).1
    have m := congrFun z i
    simp [x] at m
  obtain ⟨y,hy⟩ := surj (fun i => v i / u i)
  have z := (h _ _ ((attached_equations L u v _ y 1).mpr ⟨hy,by
    intro i
    rw [mul_one,mul_div_cancel₀ _ (nz i)]⟩)).2
  exact one_ne_zero (α := F) (congrFun z none)

end LabuteMildnessAndTameGaloisSystems

end
