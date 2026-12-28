import LabuteMildnessAndTameGaloisSystems.LmtWordFibres

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J : Type}

variable {w : A → ℕ} {W : J → List A} {n : ℕ}

def fromLetter (hs : Separated W) :
    EmptyAt n ⊕ (Σ a, Shifted w W n (w a)) → Rim w W n
  | .inl z => ⟨[], empty_normal hs, z.property.symm⟩
  | .inr ⟨a,s⟩ => ⟨a::s.val,s.property.1,(weight_cons _ _ _).trans s.property.2⟩

theorem letter_bijection (hs : Separated W) :
    Function.Bijective (fromLetter (w := w) (n := n) hs) := by
  constructor
  · rintro (z|⟨a,s⟩) (u|⟨b,t⟩) he
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · cases congrArg Subtype.val he
    · cases congrArg Subtype.val he
    · have eq : a :: s.val = b :: t.val := congrArg Subtype.val he
      obtain ⟨rfl,h⟩ := List.cons.inj eq
      rw [Subtype.ext h]
  · rintro ⟨(_|⟨a,s⟩),h,e⟩
    · exact ⟨.inl ⟨(),e.symm⟩,rfl⟩
    · exact ⟨.inr ⟨a,⟨s,h,(weight_cons _ _ _).symm.trans e⟩⟩,rfl⟩

end LabuteMildnessAndTameGaloisSystems

end
