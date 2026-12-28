import LabuteMildnessAndTameGaloisSystems.LmtAvoidance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J : Type}

theorem cancel_code {W : J → List A} (h : Separated W)
    {i j : J} {s t : List A} (he : W i ++ s = W j ++ t) : i = j ∧ s = t := by
  rcases h.2 i j s [] t he with ⟨_,rfl⟩|⟨u,hu⟩
  · exact ⟨rfl,List.append_cancel_left he⟩
  · exact (h.1 i (List.append_eq_nil_iff.mp hu.symm).1).elim

theorem code_injective {W : J → List A} (h : Separated W) : Function.Injective W :=
  fun _ _ he => (cancel_code h (congrArg (· ++ []) he)).1

end LabuteMildnessAndTameGaloisSystems

end
