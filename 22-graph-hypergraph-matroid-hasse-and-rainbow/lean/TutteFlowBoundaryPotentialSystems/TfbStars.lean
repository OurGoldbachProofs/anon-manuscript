import TutteFlowBoundaryPotentialSystems.TfbPotential

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

structure Stars (V E L : Type) where
  core : Network V E
  p : L → V
  q : L → V
  r : L → V
  s : L → V

namespace Stars

variable {V E L : Type} (D : Stars V E L)

def reduced : Network V (E ⊕ L) where
  src := Sum.elim D.core.src D.p
  tgt := Sum.elim D.core.tgt D.q

def full : Network (V ⊕ L) (E ⊕ (L × Fin 4)) where
  src := Sum.elim (fun e => Sum.inl (D.core.src e)) (fun t => Sum.inr t.1)
  tgt := Sum.elim (fun e => Sum.inl (D.core.tgt e))
    (fun t => Sum.inl (![D.p t.1, D.q t.1, D.r t.1, D.s t.1] t.2))

def fixed (a b : L → ZMod 3) : E ⊕ (L × Fin 4) → ZMod 3 :=
  Sum.elim (fun _ => 0) (fun t => ![0,0,a t.1,b t.1] t.2)

def route (f : E ⊕ L → ZMod 3) : E ⊕ (L × Fin 4) → ZMod 3 :=
  Sum.elim (fun e => f (.inl e)) (fun t => ![-f (.inr t.1), f (.inr t.1),0,0] t.2)

section Computation

variable [Fintype E] [Fintype L] [DecidableEq V] [DecidableEq L]

theorem fixed_low (a b : L → ZMod 3) (x : L) :
    boundary D.full (fixed a b) (.inr x) = a x + b x := by
  simp [boundary_apply, full, fixed, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_succ]

theorem route_low (f : E ⊕ L → ZMod 3) (x : L) :
    boundary D.full (route f) (.inr x) = 0 := by
  simp [boundary_apply, full, route, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_succ]

theorem route_high (f : E ⊕ L → ZMod 3) (v : V) :
    boundary D.full (route f) (.inl v) = boundary D.reduced f v := by
  simp only [boundary_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    by_cases hp : D.core.src e = v <;> by_cases hq : D.core.tgt e = v <;>
      simp [reduced, full, route, hp, hq]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hp : D.p x = v <;> by_cases hq : D.q x = v <;> by_cases hr : D.r x = v <;>
      simp [Fin.sum_univ_succ, reduced, full, route, hp, hq, hr]

end Computation

theorem route_nonzero (a b : L → ZMod 3) (f : E ⊕ L → ZMod 3)
    (ha : ∀ x, a x ≠ 0) (hb : ∀ x, b x ≠ 0) (hf : ∀ e, f e ≠ 0)
    (e : E ⊕ (L × Fin 4)) : (fixed (E := E) a b + route f) e ≠ 0 := by
  cases e with
  | inl e => simpa [fixed, route] using hf (.inl e)
  | inr t =>
    obtain ⟨x,j⟩ := t
    fin_cases j <;> simp [fixed, route, ha, hb, hf]

variable [Fintype E] [Fintype L] [DecidableEq V] [DecidableEq L]

theorem restore [Fintype V] (h : GroupConnected D.reduced (ZMod 3)) :
    GroupConnected D.full (ZMod 3) := by
  intro β bal
  choose a b ha hb ab using fun x : L => two_edges_cover (β (.inr x))
  let c : V ⊕ L → ZMod 3 := β - boundary D.full (fixed a b)
  have low (x : L) : c (.inr x) = 0 := by
    dsimp [c]
    rw [fixed_low, ab, sub_self]
  have total : ∑ y, c y = 0 := by
    simp only [c, Pi.sub_apply, Finset.sum_sub_distrib, bal, boundary_total, sub_zero]
  rw [Fintype.sum_sum_type] at total
  simp only [low, Finset.sum_const_zero, add_zero] at total
  obtain ⟨f,nz,eq⟩ := h (fun v => c (.inl v)) total
  refine ⟨fixed a b + route f, route_nonzero a b f ha hb nz, ?_⟩
  have hc : boundary D.full (route f) = c := by
    funext y
    cases y with
    | inl v => rw [route_high, eq]
    | inr x => rw [route_low, low]
  rw [boundary_add, hc]
  unfold c
  abel

end Stars

variable {V E F : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype F]

def joinEdges (G : Network V E) (H : Network V F) : Network V (E ⊕ F) where
  src := Sum.elim G.src H.src
  tgt := Sum.elim G.tgt H.tgt

theorem add_edges (G : Network V E) (H : Network V F) (h : GroupConnected G (ZMod 3)) :
    GroupConnected (joinEdges G H) (ZMod 3) := by
  intro b hb
  let g : F → ZMod 3 := fun _ => 1
  have he : ∑ v, (b - boundary H g) v = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hb, boundary_total, sub_zero]
  obtain ⟨f,hn,hf⟩ := h _ he
  refine ⟨Sum.elim f g, ?_, ?_⟩
  · intro e
    cases e with
    | inl e => exact hn e
    | inr _ => exact one_ne_zero
  · have eq : boundary (joinEdges G H) (Sum.elim f g) = boundary G f + boundary H g := by
      rw [boundary, Fintype.sum_sum_type]
      rfl
    rw [eq, hf, sub_add_cancel]

end Tfb
