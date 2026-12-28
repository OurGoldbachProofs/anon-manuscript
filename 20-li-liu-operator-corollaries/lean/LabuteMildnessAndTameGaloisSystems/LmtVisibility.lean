import LabuteMildnessAndTameGaloisSystems.LmtColumnExtension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B F : Type} [Field F]

theorem visible_iff (L : CrossData A B F) : Visible L ↔ ∀ j, ∃ i, L.back i j ≠ 0 := by
  classical
  constructor
  · intro h j
    by_contra k
    let y : B → F := fun a => if a=j then 1 else 0
    have he : Balance L 0 y := by
      intro i a
      have hi : L.back i j = 0 := Classical.byContradiction fun u => k ⟨i,u⟩
      by_cases e : a=j <;> simp [e,hi,y]
    have hh := congrFun (h y he) j
    simp [y] at hh
  · intro h y b
    funext j
    obtain ⟨i,hi⟩ := h j
    exact (mul_eq_zero.mp ((b i j).symm.trans (mul_zero _))).resolve_left hi

theorem zero_column_wall (L : CrossData A B F) (h : ∀ i j, L.out i j = 0) :
    ¬ Omitted L := by
  rintro ⟨x,hx⟩
  exact hx 0 (by intro i j; simp [h])

end LabuteMildnessAndTameGaloisSystems

end
