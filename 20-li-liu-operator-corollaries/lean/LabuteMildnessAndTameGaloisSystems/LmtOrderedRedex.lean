import LabuteMildnessAndTameGaloisSystems.LmtDiamondSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J D K : Type} [Field K] [Fintype D]
variable {W : J → List A} {w : A → ℕ}

theorem ordered_steps (R : System W w D K) (hs : Separated W) (f : List A → K)
    (s a b u v : List A) (i j : J)
    (e : s = a ++ W i ++ b) (k : s = (a ++ u) ++ W j ++ v)
    (ih : ∀ t, R.rank t < R.rank s → Consistent R f t) :
    values R f a i b = values R f (a ++ u) j v := by
  have z : W i ++ b = u ++ W j ++ v := by
    apply List.append_cancel_left (as := a)
    simpa only [List.append_assoc] using e.symm.trans k
  rcases hs.2 i j _ _ _ z with ⟨rfl,rfl⟩|⟨m,rfl⟩
  · simp only [List.nil_append,List.append_cancel_left_eq] at z
    rw [z,List.append_nil]
  · have hb : b = m ++ W j ++ v := by
      apply List.append_cancel_left (as := W i)
      simpa only [List.append_assoc] using z
    rw [hb,← List.append_assoc]
    exact parallel_steps R f a m v i j s (by simpa only [List.append_assoc] using k) ih

theorem all_steps (R : System W w D K) (hs : Separated W) (f : List A → K)
    (s a b u v : List A) (i j : J)
    (e : s = a ++ W i ++ b) (k : s = u ++ W j ++ v)
    (ih : ∀ t, R.rank t < R.rank s → Consistent R f t) :
    values R f a i b = values R f u j v := by
  have h := e.symm.trans k
  rw [List.append_assoc,List.append_assoc] at h
  rcases List.append_eq_append_iff.mp h with ⟨m,rfl,_⟩|⟨m,rfl,_⟩
  · exact ordered_steps R hs f s a b m v i j e k ih
  · exact (ordered_steps R hs f s u v m b j i k e ih).symm

end LabuteMildnessAndTameGaloisSystems

end
