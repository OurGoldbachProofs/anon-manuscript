import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSymMove

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

/-- Order four on the prefix, then the six triples containing the new vertex. -/
def Valid (a b c d e f g h i j : Mark) : Prop :=
  valid a b c e f h = true ∧
  cyclic a d g = false ∧ cyclic b d i = false ∧ cyclic c d j = false ∧
  cyclic e g i = false ∧ cyclic f g j = false ∧ cyclic h i j = false

def Checked (s : Score) (a b c d e f g h i j : Mark) : Prop :=
  Valid a b c d e f g h i j → orbit s a b c d e f g h i j < 0

def Extends (s : Score) (a b c e f h : Mark) : Prop :=
  ∀ d g i j, Checked s a b c d e f g h i j

theorem cyclic_left (a b c : Mark) : cyclic (rev a) c b = cyclic a b c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem cyclic_right (a b c : Mark) : cyclic b a (rev c) = cyclic a b c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem lift0 (s : Score) (a b c e f h : Mark) (he : Extends s a b c e f h) :
    Extends s (rev a) e f b c h := by
  intro d g i j hv
  have hc : Valid a b c g e f d h i j := by
    simp only [Valid, valid, Bool.not_eq_true', Bool.or_eq_false_iff, cyclic_left] at hv ⊢
    obtain ⟨⟨⟨⟨v0,v1⟩,v2⟩,v3⟩,v4,v5,v6,v7,v8,v9⟩ := hv
    exact ⟨⟨⟨⟨v0,v1⟩,v3⟩,v2⟩,v4,v7,v8,v5,v6,v9⟩
  exact move0 s a b c g e f d h i j (he _ _ _ _ hc)

theorem lift1 (s : Score) (a b c e f h : Mark) (he : Extends s a b c e f h) :
    Extends s b a c (rev e) h f := by
  intro d g i j hv
  have hc : Valid a b c d e f i h g j := by
    simp only [Valid, valid, Bool.not_eq_true', Bool.or_eq_false_iff, cyclic_right, cyclic_left] at hv ⊢
    obtain ⟨⟨⟨⟨v0,v1⟩,v2⟩,v3⟩,v4,v5,v6,v7,v8,v9⟩ := hv
    exact ⟨⟨⟨⟨v0,v2⟩,v1⟩,v3⟩,v5,v4,v6,v7,v9,v8⟩
  exact move1 s a b c d e f i h g j (he _ _ _ _ hc)

theorem lift2 (s : Score) (a b c e f h : Mark) (he : Extends s a b c e f h) :
    Extends s a c b f e (rev h) := by
  intro d g i j hv
  have hc : Valid a b c d e f g h j i := by
    simp only [Valid, valid, Bool.not_eq_true', Bool.or_eq_false_iff, cyclic_right, cyclic_left] at hv ⊢
    obtain ⟨⟨⟨⟨v0,v1⟩,v2⟩,v3⟩,v4,v5,v6,v7,v8,v9⟩ := hv
    exact ⟨⟨⟨⟨v1,v0⟩,v2⟩,v3⟩,v4,v6,v5,v8,v7,v9⟩
  exact move2 s a b c d e f g h j i (he _ _ _ _ hc)

end Chc.Five
