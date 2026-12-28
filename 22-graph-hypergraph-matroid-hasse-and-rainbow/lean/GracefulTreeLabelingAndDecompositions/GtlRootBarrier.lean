import GracefulTreeLabelingAndDecompositions.GtlBroom

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
theorem broom_arithmetic : ∀ a b c d e : Fin 6,
    a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e → 
    a.val ≠ 0 → b.val ≠ 0 → c.val ≠ 0 → d.val ≠ 0 → e.val ≠ 0 → 
    (gap a b) ≠ (gap a c) → 
    (gap a b) ≠ (a.val) → 
    (gap a b) ≠ (d.val) → 
    (gap a b) ≠ (gap d e) → 
    (gap a c) ≠ (a.val) → 
    (gap a c) ≠ (d.val) → 
    (gap a c) ≠ (gap d e) → 
    (a.val) ≠ (d.val) → 
    (a.val) ≠ (gap d e) → 
    (d.val) ≠ (gap d e) → False := by
  decide +kernel

theorem broom_no_zero {f : Fin 6 → ℕ} (h : IsGraceful broom 5 f) (z : f 3 = 0) : False := by
  let t (x : Fin 6) : Fin 6 := ⟨f x,by have := h.bound x; omega⟩
  have i : Function.Injective t := fun _ _ e => h.inj (congrArg Fin.val e)
  have nz (x : Fin 6) (p : x ≠ 3) : (t x).val ≠ 0 := by
    change f x ≠ 0
    rw [← z]
    exact h.inj.ne p
  have e0 : broom.Adj 0 1 := by unfold broom; decide
  have e1 : broom.Adj 0 2 := by unfold broom; decide
  have e2 : broom.Adj 0 3 := by unfold broom; decide
  have e3 : broom.Adj 3 4 := by unfold broom; decide
  have e4 : broom.Adj 4 5 := by unfold broom; decide
  have d01 := no_duplicate h e0 e1 (by decide)
  have d02 := no_duplicate h e0 e2 (by decide)
  have d03 := no_duplicate h e0 e3 (by decide)
  have d04 := no_duplicate h e0 e4 (by decide)
  have d12 := no_duplicate h e1 e2 (by decide)
  have d13 := no_duplicate h e1 e3 (by decide)
  have d14 := no_duplicate h e1 e4 (by decide)
  have d23 := no_duplicate h e2 e3 (by decide)
  have d24 := no_duplicate h e2 e4 (by decide)
  have d34 := no_duplicate h e3 e4 (by decide)
  have ga : gap (f 0) (f 3) = f 0 := by unfold gap; omega
  have gd : gap (f 3) (f 4) = f 4 := by unfold gap; omega
  simp only [ga,gd] at d02 d03 d12 d13 d23 d24 d34
  exact broom_arithmetic (t 0) (t 1) (t 2) (t 4) (t 5)
    (i.ne (by decide : (0 : Fin 6) ≠ 1))
    (i.ne (by decide : (0 : Fin 6) ≠ 2))
    (i.ne (by decide : (0 : Fin 6) ≠ 4))
    (i.ne (by decide : (0 : Fin 6) ≠ 5))
    (i.ne (by decide : (1 : Fin 6) ≠ 2))
    (i.ne (by decide : (1 : Fin 6) ≠ 4))
    (i.ne (by decide : (1 : Fin 6) ≠ 5))
    (i.ne (by decide : (2 : Fin 6) ≠ 4))
    (i.ne (by decide : (2 : Fin 6) ≠ 5))
    (i.ne (by decide : (4 : Fin 6) ≠ 5))
    (nz 0 (by decide)) (nz 1 (by decide)) (nz 2 (by decide)) (nz 4 (by decide)) (nz 5 (by decide))
    d01 d02 d03 d04 d12 d13 d14 d23 d24 d34

theorem broom_forbidden {f : Fin 6 → ℕ} (h : IsGraceful broom 5 f) :
    f 3 ≠ 0 ∧ f 3 ≠ 5 :=
  ⟨broom_no_zero h,fun a => broom_no_zero h.complemented (by unfold complement; omega)⟩

theorem forbidden_root_tree : ∃ (G : SimpleGraph (Fin 6)) (x : Fin 6),
    G.IsTree ∧ Graceful G 5 ∧ ∀ f, IsGraceful G 5 f → f x ≠ 0 ∧ f x ≠ 5 :=
  ⟨broom,3,broom_tree,⟨_,broom_graceful⟩,fun _ h => broom_forbidden h⟩

end GracefulTreeLabelingAndDecompositions
