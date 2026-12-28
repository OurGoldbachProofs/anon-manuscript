import NoetherCalogeroMoserAndBrauerObstructions.NcmBWallFixed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

namespace Cyclic

/-- Additive maps descended from multiplicative representatives.
The compatibility proof only requires equality on common fibers. -/
theorem wang_graph_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (R : A → B → Prop) (ht : ∀ a, ∃ b, R a b)
    (hf : ∀ a b b', R a b → R a b' → b = b')
    (ha : ∀ a b a' b', R a b → R a' b' → R (a+a') (b+b')) :
    ∃ f : A →+ B, ∀ a b, R a b → f a = b := by
  choose f h using ht
  have add (a a' : A) : f (a+a') = f a + f a' :=
    hf _ _ _ (h _) (ha _ _ _ _ (h a) (h a'))
  have zero : f 0 = 0 := by
    have e := add 0 0
    rw [add_zero] at e
    exact left_eq_add.mp e
  exact ⟨⟨⟨f,zero⟩,add⟩,fun a b hab => hf _ _ _ (h a) hab⟩

end Cyclic

end NoetherCalogeroMoserAndBrauerObstructions
