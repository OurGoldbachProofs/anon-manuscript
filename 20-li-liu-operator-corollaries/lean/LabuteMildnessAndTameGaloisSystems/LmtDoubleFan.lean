import LabuteMildnessAndTameGaloisSystems.LmtSimpleBipartition

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A : Type}

def fanPair [DecidableEq A] (a b : A) (i : A ⊕ Bool) : A × Bool :=
  match i with
  | .inl x => (x,decide (x=a))
  | .inr false => (a,false)
  | .inr true => (b,true)

theorem fan_distinct [DecidableEq A] {a b : A} (h : b ≠ a) :
    Function.Injective (fanPair a b) := by
  rintro (i|(_|_)) (j|(_|_)) e <;> simp [fanPair,h] at e ⊢ <;> grind

theorem two_fan_anick [DecidableEq A] [Fintype A] {a b : A} (h : b ≠ a)
    (K : Type) [Field K] (w : A ⊕ Bool → ℕ) (hw : ∀ i, 0 < w i) :
    StronglyFree (commutingRules K w (fun i => (fanPair a b i).1)
      (fun i => (fanPair a b i).2)) :=
  weighted_bipartite K w hw _ _ (fan_distinct h)

end LabuteMildnessAndTameGaloisSystems

end
