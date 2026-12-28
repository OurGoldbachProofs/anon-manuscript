import LabuteMildnessAndTameGaloisSystems.LmtRedexChoice

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J D K : Type} [Field K] [Fintype D]
variable {W : J → List A} {w : A → ℕ}

def reduceStep (R : System W w D K) (g : List A → K) (s : List A)
    (f : ∀ t, R.rank t < R.rank s → K) : K := by
  classical
  exact if h : Normal W s then g s else
    let z := Classical.choice (reducible_word h)
    ∑ d, R.coeff z.val.2.1 d * f (contract R z d) (contract_lt R z d)

def evaluate (R : System W w D K) (g : List A → K) : List A → K :=
  (measure R.rank).wf.fix (C := fun _ => K) (reduceStep R g)

theorem eval_step (R : System W w D K) (g : List A → K) (s : List A) :
    evaluate R g s = reduceStep R g s (fun t _ => evaluate R g t) :=
  WellFounded.fix_eq _ _ _

theorem eval_normal (R : System W w D K) (g : List A → K) {s : List A}
    (h : Normal W s) : evaluate R g s = g s := by
  rw [eval_step]
  simp [reduceStep,h]

theorem eval_redex (R : System W w D K) (g : List A → K) {s : List A}
    (h : ¬ Normal W s) :
    ∃ a i b, s = a ++ W i ++ b ∧ evaluate R g s = values R (evaluate R g) a i b := by
  let z := Classical.choice (reducible_word h)
  refine ⟨_,_,_,z.property,?_⟩
  rw [eval_step]
  simp only [reduceStep,h,↓reduceDIte]
  rfl

end LabuteMildnessAndTameGaloisSystems

end
