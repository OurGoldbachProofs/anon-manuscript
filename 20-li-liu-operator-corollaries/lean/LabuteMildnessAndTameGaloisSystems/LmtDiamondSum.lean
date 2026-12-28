import LabuteMildnessAndTameGaloisSystems.LmtReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J D K : Type} [Field K] [Fintype D]
variable {W : J → List A} {w : A → ℕ}

theorem parallel_steps (R : System W w D K) (f : List A → K)
    (a b c : List A) (i j : J) (s : List A) (he : s = a ++ W i ++ b ++ W j ++ c)
    (ih : ∀ t, R.rank t < R.rank s → Consistent R f t) :
    values R f a i (b ++ W j ++ c) = values R f (a ++ W i ++ b) j c := by
  subst s
  have h₁ (d : D) : f (a ++ R.rhs i d ++ (b ++ W j ++ c)) =
      values R f (a ++ R.rhs i d ++ b) j c := by
    apply ih
    · simpa only [List.append_assoc] using R.lower i d a (b ++ W j ++ c)
    · simp only [List.append_assoc]
  have h₂ (d : D) : f (a ++ W i ++ b ++ R.rhs j d ++ c) =
      values R f a i (b ++ R.rhs j d ++ c) := by
    apply ih
    · exact R.lower _ _ _ _
    · simp only [List.append_assoc]
  unfold values
  simp only [h₁,h₂]
  simp only [values,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_left_comm]
  simp only [List.append_assoc]

end LabuteMildnessAndTameGaloisSystems

end
