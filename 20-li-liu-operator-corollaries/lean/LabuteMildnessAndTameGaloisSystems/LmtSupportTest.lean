import LabuteMildnessAndTameGaloisSystems.LmtVisibility
import LabuteMildnessAndTameGaloisSystems.LmtSharpColumn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B F : Type} [Field F]

def Escape (L : CrossData A B F) : Prop :=
  ∃ i j, L.out i j ≠ 0 ∧
    (L.back i j = 0 ∨ ∃ k, k ≠ i ∧ L.back k j ≠ 0)

theorem escape_omitted {L : CrossData A B F} (e : Escape L) : Omitted L := by
  classical
  obtain ⟨i,j,hi,w⟩ := e
  let x : A → F := fun k => if k=i then 1 else 0
  refine ⟨x,fun y h => ?_⟩
  have t := h i j
  simp [x] at t
  rcases w with hv|⟨k,ne,hk⟩
  · exact hi (by rw [t,hv,zero_mul])
  · have u := h k j
    have hz : y j = 0 := (mul_eq_zero.mp (u.symm.trans (by simp [x,ne]))).resolve_left hk
    exact hi (by rw [t,hz,mul_zero])

theorem escape_of_omitted {L : CrossData A B F} (vis : Visible L) (ho : Omitted L) :
    Escape L := by
  classical
  obtain ⟨x,hx⟩ := ho
  choose f hf using (visible_iff L).mp vis
  by_contra hn
  apply hx (fun j => L.out (f j) j * x (f j) / L.back (f j) j)
  intro i j
  by_cases e : f j = i
  · subst i
    rw [mul_div_cancel₀ _ (hf j)]
  · have a : L.out i j = 0 := Classical.byContradiction fun ha =>
      hn ⟨i,j,ha,Or.inr ⟨f j,e,hf j⟩⟩
    have b : L.out (f j) j = 0 ∨ L.back i j = 0 := by
      by_cases k : L.out (f j) j = 0
      · exact Or.inl k
      exact Or.inr (Classical.byContradiction fun hi => hn ⟨f j,j,k,Or.inr ⟨i,Ne.symm e,hi⟩⟩)
    rcases b with t|t <;> simp [a,t]

theorem one_vertex_support (L : CrossData A B F) :
    (∃ u v, Rigid (attachColumn L u v)) ↔ (∀ j, ∃ i, L.back i j ≠ 0) ∧ Escape L := by
  rw [sharp_column,← visible_iff]
  exact ⟨fun h => ⟨h.1,escape_of_omitted h.1 h.2⟩,fun h => ⟨h.1,escape_omitted h.2⟩⟩

end LabuteMildnessAndTameGaloisSystems

end
