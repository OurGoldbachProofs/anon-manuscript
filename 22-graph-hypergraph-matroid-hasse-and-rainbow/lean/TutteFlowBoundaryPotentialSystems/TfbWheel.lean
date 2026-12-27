import TutteFlowBoundaryPotentialSystems.TfbStars

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

set_option maxHeartbeats 2000000

def evenWheel : Network (Fin 5) (Fin 8) where
  src := ![0,1,2,3,0,1,2,3]
  tgt := ![1,2,3,0,4,4,4,4]

theorem wheel_choices :
    ∀ a b c d : ZMod 3, ∃ x y z w : ZMod 3,
      x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ w ≠ 0 ∧
      a-x+w ≠ 0 ∧ b-y+x ≠ 0 ∧ c-z+y ≠ 0 ∧ d-w+z ≠ 0 := by
  decide +kernel

theorem wheel_rows (f : Fin 8 → ZMod 3) :
    boundary evenWheel f = ![f 0-f 3+f 4, f 1-f 0+f 5, f 2-f 1+f 6,
      f 3-f 2+f 7, -f 4-f 5-f 6-f 7] := by
  funext v
  fin_cases v <;> simp [boundary_apply, evenWheel, Fin.sum_univ_succ] <;> abel

theorem wheel_four_group : GroupConnected evenWheel (ZMod 3) := by
  intro b hb
  obtain ⟨x,y,z,w,hx,hy,hz,hw,ha,hc,hd,he⟩ := wheel_choices (b 0) (b 1) (b 2) (b 3)
  refine ⟨![x,y,z,w,b 0-x+w,b 1-y+x,b 2-z+y,b 3-w+z], ?_, ?_⟩
  · intro i
    fin_cases i <;> first | exact hx | exact hy | exact hz | exact hw | exact ha | exact hc | exact hd | exact he
  · rw [wheel_rows]
    funext v
    have sum : b 0 + b 1 + b 2 + b 3 + b 4 = 0 := by
      simpa [Fin.sum_univ_succ, add_assoc] using hb
    fin_cases v <;> simp
    linear_combination -sum

variable {V E : Type}

def attachTwo (G : Network V E) (a b : V) : Network (Option V) (E ⊕ Bool) where
  src := Sum.elim (fun e => some (G.src e)) (fun _ => none)
  tgt := Sum.elim (fun e => some (G.tgt e)) (fun t => some (if t then b else a))

def ports (x y : ZMod 3) (t : Bool) : ZMod 3 := if t then y else x

variable [Fintype E] [DecidableEq V]

theorem attach_new (G : Network V E) (a b : V) (x y : ZMod 3) (f : E → ZMod 3) :
    boundary (attachTwo G a b) (Sum.elim f (ports x y)) none = x+y := by
  simp [boundary_apply, attachTwo, ports, Fintype.sum_sum_type, add_comm]

theorem attach_old (G : Network V E) (a b : V) (x y : ZMod 3) (f : E → ZMod 3) (v : V) :
    boundary (attachTwo G a b) (Sum.elim f (ports x y)) (some v) =
      boundary G f v - point a x v - point b y v := by
  simp [boundary_apply, attachTwo, ports, point, Fintype.sum_sum_type]
  abel

theorem attach_preserves [Fintype V] (G : Network V E) (a b : V)
    (h : GroupConnected G (ZMod 3)) : GroupConnected (attachTwo G a b) (ZMod 3) := by
  intro β total
  obtain ⟨x,y,nx,ny,xy⟩ := two_edges_cover (β none)
  let t : V → ZMod 3 := fun v => β (some v) + point a x v + point b y v
  have ht : ∑ v, t v = 0 := by
    rw [Fintype.sum_option] at total
    simp [t, point, Finset.sum_add_distrib]
    rw [add_assoc, xy, add_comm]
    exact total
  obtain ⟨f,nf,hf⟩ := h t ht
  refine ⟨Sum.elim f (ports x y), ?_, ?_⟩
  · intro e
    cases e with
    | inl i => exact nf i
    | inr i => cases i <;> first | exact nx | exact ny
  · funext u
    cases u with
    | none => exact (attach_new G a b x y f).trans xy
    | some v =>
      rw [attach_old, hf]
      unfold t
      abel

end Tfb
