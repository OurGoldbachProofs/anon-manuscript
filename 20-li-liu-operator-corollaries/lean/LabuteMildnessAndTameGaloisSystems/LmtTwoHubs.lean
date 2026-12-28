import LabuteMildnessAndTameGaloisSystems.LmtSupportTest

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B F : Type} [Field F]

def starInput (a : A) [DecidableEq A] : CrossData A Unit F :=
  ⟨fun i _ => if i = a then 1 else 0,fun _ _ => 1⟩

theorem two_hubs (a b : A) [DecidableEq A] (ne : b ≠ a) :
    ∃ u v, Rigid (attachColumn (starInput a : CrossData A Unit F) u v) := by
  apply (one_vertex_support _).mpr
  refine ⟨fun _ => ⟨a,one_ne_zero⟩,a,(),?_,Or.inr ⟨b,ne,one_ne_zero⟩⟩
  simp [starInput]

theorem star_defect (L : CrossData A Unit F) : ¬ Rigid L := by
  classical
  intro h
  by_cases z : ∃ i, L.out i () = 0
  · obtain ⟨i,hi⟩ := z
    let x : A → F := fun j => if j=i then 1 else 0
    have hx : Balance L x 0 := by
      rintro j ⟨⟩
      by_cases e : j=i <;> simp [x,e,hi]
    have t := congrFun (h x 0 hx).1 i
    simp [x] at t
  · have hn (i : A) : L.out i () ≠ 0 := fun hi => z ⟨i,hi⟩
    have b : Balance L (fun i => L.back i () / L.out i ()) 1 := by
      rintro i ⟨⟩
      simp [mul_div_cancel₀ _ (hn i)]
    exact one_ne_zero (α := F) (congrFun (h _ _ b).2 ())

end LabuteMildnessAndTameGaloisSystems

end
