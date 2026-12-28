import LabuteMildnessAndTameGaloisSystems.LmtOrderedWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A : Type} [LinearOrder A]

theorem lex_tail {w : A → ℕ} (hw : ∀ i, 0 < w i)
    {s t : List A} (eq : weight w s = weight w t)
    (e : List.Lex (· < ·) s t) (b : List A) :
    List.Lex (· < ·) (s++b) (t++b) := by
  induction e with
  | nil =>
    simp only [weight_cons] at eq
    change 0 = _ at eq
    exact (Nat.ne_of_lt (Nat.add_pos_left (hw _) _) eq).elim
  | rel h => exact List.Lex.rel h
  | cons _ ih =>
    rw [weight_cons,weight_cons] at eq
    exact List.Lex.cons (ih (Nat.add_left_cancel eq))

theorem weighted_lex_stable {w : A → ℕ} (hw : ∀ i, 0 < w i)
    {s t : List A} (h : DegreeLex w (· < ·) s t) (a b : List A) :
    DegreeLex w (· < ·) (a++s++b) (a++t++b) := by
  apply degree_lex_context w _ _ h
  intro c d u v hu hv
  rw [List.append_assoc,List.append_assoc]
  exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _
    (lex_tail hw hu ((List.lt_iff_lex_lt _ _).mp hv) d) c)

end LabuteMildnessAndTameGaloisSystems

end
