import LabuteMildnessAndTameGaloisSystems.LmtReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J D K : Type}
variable {W : J → List A} {w : A → ℕ}

def Redex (W : J → List A) (s : List A) :=
  {q : List A × J × List A // s = q.1 ++ W q.2.1 ++ q.2.2}

theorem reducible_word {s : List A} (h : ¬ Normal W s) : Nonempty (Redex W s) := by
  unfold Normal at h
  push Not at h
  obtain ⟨i,a,b,e⟩ := h
  exact ⟨⟨(a,i,b),e⟩⟩

def contract (R : System W w D K) {s : List A} (z : Redex W s) (d : D) : List A :=
  z.val.1 ++ R.rhs z.val.2.1 d ++ z.val.2.2

theorem contract_lt (R : System W w D K) {s : List A} (z : Redex W s) (d : D) :
    R.rank (contract R z d) < R.rank s :=
  (R.lower _ _ _ _).trans_eq (congrArg R.rank z.property.symm)

end LabuteMildnessAndTameGaloisSystems

end
