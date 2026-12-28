import MalleConjectureAndStackyTamagawaSystems.MstPermWreathOrbits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α : Type*} {A : Subgroup (Equiv.Perm α)}

theorem powerConjugate_iff_isConj (x y : A) (k : ℕ) :
    powerConjugate A x.val y.val k ↔ IsConj (x ^ k) y := by
  rw [isConj_iff]
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨⟨u, hu⟩, Subtype.ext he⟩
  · rintro ⟨u, he⟩
    exact ⟨u.val, u.property, congrArg Subtype.val he⟩

variable [Fintype α]

theorem permIndex_of_isConj {x y : A} (h : IsConj x y) :
    permIndex x.val = permIndex y.val := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp h
  exact (permIndex_conj x.val u.val).symm

/-- The weight on conjugacy classes induced by an actual permutation action. -/
noncomputable def permClassIndex (A : Subgroup (Equiv.Perm α)) : ConjClasses A → ℕ :=
  Quotient.lift (s := IsConj.setoid A) (fun x : A => permIndex x.val)
    (fun _ _ h => permIndex_of_isConj h)

theorem permClassIndex_mk (x : A) :
    permClassIndex A (ConjClasses.mk x) = permIndex x.val := rfl

theorem permClassIndex_zero (c : ConjClasses A) : permClassIndex A c = 0 ↔ c = 1 := by
  obtain ⟨x, rfl⟩ := c.exists_rep
  constructor
  · intro hx
    rw [permClassIndex_mk, permIndex_eq_zero_iff] at hx
    exact congrArg ConjClasses.mk (show x = 1 from Subtype.ext hx)
  · intro he
    rw [he, ConjClasses.one_eq_mk_one, permClassIndex_mk]
    exact permIndex_one

end MalleConjectureAndStackyTamagawaSystems
