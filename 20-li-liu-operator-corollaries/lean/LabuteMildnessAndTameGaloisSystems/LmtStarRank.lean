import LabuteMildnessAndTameGaloisSystems.LmtRealRow
import LabuteMildnessAndTameGaloisSystems.LmtTwoHubs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B F : Type} [Field F]

theorem empty_base_star (L : CrossData A B F) (h : ∀ i j, L.out i j = 0) (u v : A → F) :
    ¬ Rigid (attachColumn L u v) :=
  fun r => zero_column_wall L h (omitted_of_attach _ _ _ r)

theorem real_star_wall (L S : A → Unit → F) : ¬ RealRigid L S := by
  classical
  intro r
  have nz (i : A) : L i () ≠ 0 := by
    intro h
    have e := connected_of_real r (fun a => if a=i then 1 else 0) 0 (by
      rintro j ⟨⟩ n
      have hji : j ≠ i := by intro t; subst j; exact n h
      simp [hji]) i ()
    simp at e
  apply one_ne_zero (α := F)
  apply (r (fun i => -S i () / L i ()) 0 1 ?_).1
  rintro i ⟨⟩
  simp [mul_div_cancel₀ _ (nz i)]

end LabuteMildnessAndTameGaloisSystems

end
