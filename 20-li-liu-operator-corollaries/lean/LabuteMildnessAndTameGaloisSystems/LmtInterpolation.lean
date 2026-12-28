import LabuteMildnessAndTameGaloisSystems.LmtGradedDual

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J D K : Type} [Field K] [Fintype D]
variable {W : J → List A} {w : A → ℕ}

theorem homogeneous_evaluation (R : System W w D K) (g : List A → K) (n : ℕ)
    (h : ∀ t, weight w t ≠ n → g t = 0) (t : List A) :
    weight w t ≠ n → evaluate R g t = 0 := by
  induction t using (measure R.rank).wf.induction with
  | h t ih =>
    intro ht
    by_cases ok : Normal W t
    · rw [eval_normal R g ok,h t ht]
    obtain ⟨a,i,b,rfl,e⟩ := eval_redex R g ok
    rw [e]
    apply Finset.sum_eq_zero
    intro d _
    rw [ih _ (R.lower i d a b) (by rwa [replacement_degree]),mul_zero]

theorem restrict_surjective (R : System W w D K) (hs : Separated W) (n : ℕ) :
    Function.Surjective (restrictDual R n) := by
  classical
  intro f
  let g : List A → K := fun s => if h : Normal W s ∧ weight w s = n then f ⟨s,h⟩ else 0
  have h : ∀ t, weight w t ≠ n → g t = 0 := fun t ht => by simp [g,ht]
  refine ⟨⟨evaluate R g,diamond R hs g,homogeneous_evaluation R g n h⟩,?_⟩
  funext s
  change evaluate R g s.val = _
  rw [eval_normal R g s.property.1]
  simp [g,s.property]

end LabuteMildnessAndTameGaloisSystems

end
