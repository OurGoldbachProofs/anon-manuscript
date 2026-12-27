import ListEdgeColoringPfaffianAndBurnsideSystems.LecDifferences

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Cyclic
variable {p : ℕ} [Fact p.Prime]

noncomputable def decode (hp : Odd p) (x : Half p → ZMod p) : ZMod p → ZMod p :=
  Delta.col Subtype.val x ∘ (index hp).symm

theorem eval_rep (hp : Odd p) (x : Half p → ZMod p) (i : Option (Half p × Bool)) :
    decode hp x (reps p i) = Delta.col Subtype.val x i := by
  change Delta.col Subtype.val x ((index hp).symm (index hp i)) = _
  rw [Equiv.symm_apply_apply]

theorem eval_zero (hp : Odd p) (x : Half p → ZMod p) : decode hp x 0 = 0 :=
  eval_rep hp x none

theorem eval_pos (hp : Odd p) (x : Half p → ZMod p) (i : Half p) :
    decode hp x i.val = x i := eval_rep hp x (some (i, false))

theorem eval_neg (hp : Odd p) (x : Half p → ZMod p) (i : Half p) :
    decode hp x (-i.val) = x i - i.val := eval_rep hp x (some (i, true))

theorem decode_symm (hp : Odd p) (x : Half p → ZMod p) (z : ZMod p) :
    decode hp x (-z) = decode hp x z - z := by
  obtain ⟨_ | ⟨i, _ | _⟩, rfl⟩ := (cover hp).2 z
  · simp [reps]
  · simp only [reps, eval_neg, eval_pos]
  simp only [reps, neg_neg, eval_pos, eval_neg]
  abel

theorem realize (hp : Odd p) (x : Half p → ZMod p)
    (hx : Function.Injective (decode hp x)) : x ∈ Set.range positions := by
  let f := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hx)
  exact ⟨⟨f, eval_zero hp x, decode_symm hp x⟩, funext (eval_pos hp x)⟩

theorem decode_positions (hp : Odd p) (f : Layers.Starter p) : decode hp (positions f) = f.val := by
  unfold decode
  rw [encode hp]
  funext i
  simp

end Cyclic

end Lec
