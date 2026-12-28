import LabuteMildnessAndTameGaloisSystems.LmtLexContext
import Mathlib.Data.Set.Card

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A : Type} [LinearOrder A]

def earlier (w : A → ℕ) (s : List A) :=
  {t : List A | weight w t = weight w s ∧ t < s}

theorem earlier_finite [Finite A] {w : A → ℕ} (hw : ∀ i, 0 < w i) (s : List A) :
    (earlier w s).Finite :=
  (finite_slice w hw _).subset fun _ h => h.1.le

theorem earlier_strict [Finite A] {w : A → ℕ} (hw : ∀ i, 0 < w i)
    {s t : List A} (e : weight w s = weight w t) (lt : s < t) :
    (earlier w s).ncard < (earlier w t).ncard := by
  apply Set.ncard_lt_ncard _ (earlier_finite hw t)
  refine ⟨fun _ h => ⟨h.1.trans e,h.2.trans lt⟩,fun h => ?_⟩
  exact (lt_irrefl s) (h (show s ∈ earlier w t from ⟨e,lt⟩)).2

end LabuteMildnessAndTameGaloisSystems

end
