import LabuteMildnessAndTameGaloisSystems.LmtMixedLeaders

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A : Type} [Fintype A] {D K : Type} [Fintype D] [Field K]

theorem star_cubic (a b : A) (ne : b ≠ a) (w : Option A → ℕ) (hw : ∀ x, 0 < w x)
    (R : System (mixedLeaders (fun _ : A => b) id a) w D K) : StronglyFree R :=
  mixed_anick _ _ _ (fun _ => ne) (fun _ _ t => congrArg Prod.snd t) _ hw R

end LabuteMildnessAndTameGaloisSystems

end
