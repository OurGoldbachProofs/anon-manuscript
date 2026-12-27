import SerreConjectureIITrialityAndExceptional.SctRootPermutation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

structure Frame where
  v : Fin 8 → Vec
  w : Vec
  m : ℤ
  hr : ∀ i, IsRoot (v i)
  rigid : ∀ x y : Vec, (∀ j, dot (v j) x = dot (v j) y) → x = y

def regularGroup (w : Vec) (m : ℤ) : Subgroup (Equiv.Perm Root) :=
  Subgroup.closure {g | ∃ x : Root, m ∣ dot x.val w ∧ mirror x = g}

theorem regular_le (w : Vec) (m : ℤ) : regularGroup w m ≤ weyl := by
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨x,_,rfl⟩
  exact Subgroup.subset_closure ⟨x,rfl⟩

theorem preservedClass {w : Vec} {m : ℤ} {g : Equiv.Perm Root}
    (hg : g ∈ regularGroup w m) (x : Root) :
    m ∣ dot (g x).val w - dot x.val w := by
  induction hg using Subgroup.closure_induction generalizing x with
  | mem g h =>
    obtain ⟨y,hy,rfl⟩ := h
    change m ∣ dot (reflection x.val y.val) w - dot x.val w
    rw [reflection,dotSub,sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right hy _)
  | one => simp
  | mul f g _ _ hf hg =>
    have a := dvd_add (hf (g x)) (hg x)
    rw [sub_add_sub_cancel] at a
    exact a
  | inv g _ h =>
    have a := h (g.symm x)
    rw [Equiv.apply_symm_apply] at a
    exact dvd_sub_comm.mp a

theorem allGroup : regularGroup 0 1 = weyl := by
  apply le_antisymm (regular_le _ _) ((Subgroup.closure_le _).mpr ?_)
  rintro g ⟨x,rfl⟩
  exact Subgroup.subset_closure ⟨x,one_dvd _,rfl⟩

end SerreConjectureIITrialityAndExceptional.E8
