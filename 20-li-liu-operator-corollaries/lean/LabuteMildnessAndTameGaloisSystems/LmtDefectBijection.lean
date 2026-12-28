import LabuteMildnessAndTameGaloisSystems.LmtWordFibres
import LabuteMildnessAndTameGaloisSystems.LmtCodeCancellation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J : Type}

variable {w : A → ℕ} {W : J → List A} {n : ℕ}

def fromDefect (hs : Separated W) :
    Slice w W n ⊕ (Σ i, Shifted w W n (weight w (W i))) → Rim w W n
  | .inl s => ⟨s.val,normal_boundary s.property.1,s.property.2⟩
  | .inr ⟨i,s⟩ => ⟨W i ++ s.val,relation_boundary hs i s.property.1,
      (weight_append _ _ _).trans s.property.2⟩

theorem defect_bijection (hs : Separated W) :
    Function.Bijective (fromDefect (w := w) (n := n) hs) := by
  constructor
  · rintro (z|⟨i,s⟩) (u|⟨j,t⟩) he
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun a : Rim w W n => a.val) he))
    · exact (z.property.1 j [] t.val (congrArg Subtype.val he)).elim
    · exact (u.property.1 i [] s.val (congrArg Subtype.val he.symm)).elim
    · have eq : W i ++ s.val = W j ++ t.val := congrArg Subtype.val he
      obtain ⟨rfl,h⟩ := cancel_code hs eq
      rw [Subtype.ext h]
  · rintro ⟨s,h,e⟩
    by_cases ok : Normal W s
    · exact ⟨.inl ⟨s,ok,e⟩,rfl⟩
    · obtain ⟨i,t,rfl,ht⟩ := first_defect hs h ok
      exact ⟨.inr ⟨i,⟨t,ht,(weight_append _ _ _).symm.trans e⟩⟩,rfl⟩

end LabuteMildnessAndTameGaloisSystems

end
