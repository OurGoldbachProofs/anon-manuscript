import TutteFlowBoundaryPotentialSystems.TfbWheel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

variable {V W E F : Type}

def glue (G : Network V E) (H : Network W F) (p q : V) (r s : W) :
    Network (V ⊕ W) (E ⊕ (F ⊕ Bool)) where
  src := Sum.elim (fun e => Sum.inl (G.src e))
    (Sum.elim (fun e => Sum.inr (H.src e)) (fun t => Sum.inl (if t then q else p)))
  tgt := Sum.elim (fun e => Sum.inl (G.tgt e))
    (Sum.elim (fun e => Sum.inr (H.tgt e)) (fun t => Sum.inr (if t then s else r)))

variable [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq W]

theorem glue_left (G : Network V E) (H : Network W F) (p q : V) (r s : W)
    (x y : ZMod 3) (f : E → ZMod 3) (g : F → ZMod 3) (v : V) :
    boundary (glue G H p q r s) (Sum.elim f (Sum.elim g (ports x y))) (.inl v) =
      boundary G f v + point p x v + point q y v := by
  simp [boundary_apply, glue, ports, point, Fintype.sum_sum_type]
  abel

theorem glue_right (G : Network V E) (H : Network W F) (p q : V) (r s : W)
    (x y : ZMod 3) (f : E → ZMod 3) (g : F → ZMod 3) (w : W) :
    boundary (glue G H p q r s) (Sum.elim f (Sum.elim g (ports x y))) (.inr w) =
      boundary H g w - point r x w - point s y w := by
  simp [boundary_apply, glue, ports, point, Fintype.sum_sum_type]
  abel

theorem glue_preserves [Fintype V] [Fintype W]
    (G : Network V E) (H : Network W F) (p q : V) (r s : W)
    (left : GroupConnected G (ZMod 3)) (right : GroupConnected H (ZMod 3)) :
    GroupConnected (glue G H p q r s) (ZMod 3) := by
  intro b hb
  rw [Fintype.sum_sum_type] at hb
  obtain ⟨x,y,nx,ny,eq⟩ := two_edges_cover (∑ v : V, b (.inl v))
  let u : V → ZMod 3 := fun v => b (.inl v) - point p x v - point q y v
  let t : W → ZMod 3 := fun w => b (.inr w) + point r x w + point s y w
  have hu : ∑ v, u v = 0 := by
    simp [u, point, Finset.sum_sub_distrib]
    rw [← eq]
    abel
  have ht : ∑ w, t w = 0 := by
    simp [t, point, Finset.sum_add_distrib]
    rw [add_assoc, eq, add_comm]
    exact hb
  obtain ⟨f,nf,hf⟩ := left u hu
  obtain ⟨g,ng,hg⟩ := right t ht
  refine ⟨Sum.elim f (Sum.elim g (ports x y)), ?_, ?_⟩
  · intro e
    rcases e with i | j | k
    · exact nf i
    · exact ng j
    · cases k <;> first | exact nx | exact ny
  · funext a
    cases a with
    | inl v =>
      rw [glue_left, hf]
      unfold u
      abel
    | inr w =>
      rw [glue_right, hg]
      unfold t
      abel

end Tfb
