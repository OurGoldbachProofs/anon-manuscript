import LabuteMildnessAndTameGaloisSystems.LmtWordDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J : Type}

def Normal (W : J → List A) (s : List A) : Prop :=
  ∀ (i : J) (a b : List A), s ≠ a ++ W i ++ b

def Separated (W : J → List A) : Prop :=
  (∀ i, W i ≠ []) ∧ ∀ i j (z a b : List A),
    W i ++ z = a ++ W j ++ b → (a = [] ∧ i = j) ∨ ∃ r, a = W i ++ r

theorem normal_tail {W : J → List A} {s : List A} (u : List A)
    (h : Normal W (u++s)) : Normal W s := by
  intro i a b he
  apply h i (u++a) b
  simp [he]

theorem empty_normal {W : J → List A} (h : Separated W) : Normal W [] := by
  intro i a b he
  simp only [eq_comm (a := ([] : List A)),List.append_eq_nil_iff] at he
  exact h.1 i he.1.2

theorem suffix_clean {W : J → List A} (h : Separated W)
    {i : J} {a : A} {s t : List A} (e : W i = a::s) (hn : Normal W t) :
    Normal W (s++t) := by
  intro j x y he
  have k : W i ++ t = (a::x) ++ W j ++ y := by rw [e]; exact congrArg (List.cons a) he
  rcases h.2 i j _ _ _ k with ⟨u,_⟩|⟨r,er⟩
  · cases u
  · rw [er,List.append_assoc,List.append_assoc] at k
    exact hn j r y (by simpa using List.append_cancel_left k)

end LabuteMildnessAndTameGaloisSystems

end
