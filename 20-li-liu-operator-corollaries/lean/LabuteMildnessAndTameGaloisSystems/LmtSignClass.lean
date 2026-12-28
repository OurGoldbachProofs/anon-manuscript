import LabuteMildnessAndTameGaloisSystems.LmtRealRow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B F : Type} [Field F]

def Gradient (L S : A → B → F) : Prop :=
  ∃ x : A → F, ∃ y : B → F, ∀ i j, S i j = L i j * (y j - x i)

theorem real_iff (L S : A → B → F) :
    RealRigid L S ↔ ConnectedCut L ∧ ¬ Gradient L S := by
  constructor
  · intro h
    refine ⟨connected_of_real h,?_⟩
    rintro ⟨x,y,e⟩
    apply one_ne_zero (α := F)
    apply (h x y 1 ?_).1
    intro i j
    rw [e]
    ring
  · rintro ⟨h,g⟩ x y z k
    have he : z = 0 := by
      by_contra hn
      refine g ⟨fun i => x i / z,fun j => y j / z,?_⟩
      intro i j
      rw [← sub_div,← mul_div_assoc,eq_div_iff hn]
      rw [← neg_sub, mul_neg]
      exact eq_neg_of_add_eq_zero_right (k i j)
    refine ⟨he,h _ _ ?_⟩
    intro i j hij
    have hh := k i j
    rw [he,mul_zero,add_zero] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hij)

theorem change_lift {L S T : A → B → F} (e : Gradient L T) :
    RealRigid L (fun i j => S i j + T i j) ↔ RealRigid L S := by
  obtain ⟨a,b,h⟩ := e
  rw [real_iff,real_iff]
  refine and_congr_right fun _ => not_congr ?_
  constructor
  · rintro ⟨x,y,w⟩
    refine ⟨fun i => x i-a i,fun j => y j-b j,fun i j => ?_⟩
    have t := w i j
    dsimp only at t
    rw [h] at t
    rw [eq_sub_of_add_eq t]
    ring
  · rintro ⟨x,y,w⟩
    refine ⟨fun i => x i+a i,fun j => y j+b j,fun i j => ?_⟩
    dsimp only
    rw [w,h]
    ring

end LabuteMildnessAndTameGaloisSystems

end
