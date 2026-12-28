import LabuteMildnessAndTameGaloisSystems.LmtOrderedRedex
import LabuteMildnessAndTameGaloisSystems.LmtEvaluation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J D K : Type} [Field K] [Fintype D]
variable {W : J → List A} {w : A → ℕ}

theorem diamond (R : System W w D K) (hs : Separated W) (g : List A → K)
    (s : List A) : Consistent R (evaluate R g) s := by
  induction s using (measure R.rank).wf.induction with
  | h s ih =>
    intro a i b e
    obtain ⟨u,j,v,k,h⟩ := eval_redex R g (s := s) (fun z => z i a b e)
    exact h.trans (all_steps R hs _ s u v a b j i k e ih)

theorem reduce_unique (R : System W w D K) (f g : List A → K)
    (hf : ∀ s, Consistent R f s) (hg : ∀ s, Consistent R g s)
    (eq : ∀ s, Normal W s → f s = g s) : f = g := by
  funext s
  induction s using (measure R.rank).wf.induction with
  | h s ih =>
    by_cases ok : Normal W s
    · exact eq s ok
    obtain ⟨⟨⟨a,i,b⟩,e⟩⟩ := reducible_word ok
    change s = a ++ W i ++ b at e
    rw [hf s a i b e,hg s a i b e]
    exact Finset.sum_congr rfl fun d _ => congrArg (R.coeff i d * ·)
      (ih _ ((R.lower i d a b).trans_eq (congrArg R.rank e.symm)))

end LabuteMildnessAndTameGaloisSystems

end
