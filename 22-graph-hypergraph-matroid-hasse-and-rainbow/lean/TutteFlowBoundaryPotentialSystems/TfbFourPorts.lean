import TutteFlowBoundaryPotentialSystems.TfbKochol

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb.Kochol

variable {V E : Type} [Fintype E]

def Mixed (s : V → Bool) : Prop := (∃ v, s v = true) ∧ (∃ v, s v = false)

def Strong (G : Network V E) (t : Fin 4 → V) (k : ℕ) : Prop :=
  ∀ s : V → Bool, Mixed s → ∀ z : Bool, k ≤ cut G s + ∑ i, changeCost (s (t i)) z

def ExtFour [DecidableEq V] (G : Network V E) (t : Fin 4 → V) (p : Fin 4 → ZMod 3) : Prop :=
  ∃ g : E → ZMod 3, (∀ e, g e ≠ 0) ∧ ∀ v,
    boundary G g v + ∑ j, point (t j) (p j) v = 0

def fourth (G : Network V E) (t : Fin 4 → V) : Network (Option V) (E ⊕ Fin 4) where
  src := Sum.elim (fun e => some (G.src e)) (fun i => some (t i))
  tgt := Sum.elim (fun e => some (G.tgt e)) (fun _ => none)

theorem mixed_restrict (s : Option V → Bool) (h : Mixed s)
    (hn : ¬Mixed (fun v => s (some v))) : ∀ v, s (some v) ≠ s none := by
  intro v hv
  apply hn
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
  constructor
  · cases x with
    | none => exact ⟨v,hv.trans hx⟩
    | some x => exact ⟨x,hx⟩
  · cases y with
    | none => exact ⟨v,hv.trans hy⟩
    | some y => exact ⟨y,hy⟩

theorem fourth_strong (G : Network V E) (t : Fin 4 → V) (h : Strong G t 4) :
    EdgeConnected (fourth G t) 4 := by
  intro s hx hy
  rw [cut,Fintype.sum_sum_type]
  change 4 ≤ cut G (fun v => s (some v)) + ∑ j, changeCost (s (some (t j))) (s none)
  by_cases hh : Mixed (fun v => s (some v))
  · exact h _ hh _
  · simp [changeCost,mixed_restrict s ⟨hx,hy⟩ hh]

theorem fifth_strong (G : Network V E) (t : Fin 4 → V) (h : Strong G t 5) :
    EdgeConnected (rooted G (Fin.cons (t 0) t)) 5 := by
  intro s hx hy
  rw [rooted_cut]
  by_cases hh : Mixed (fun v => s (some v))
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_succ]
    exact le_trans (h _ hh _) (Nat.add_le_add_left (Nat.le_add_left _ _) _)
  · simp [changeCost,mixed_restrict s ⟨hx,hy⟩ hh]

section Extension
variable [DecidableEq V]

theorem fourth_ports (G : Network V E) (t : Fin 4 → V)
    (h : HasFlow (fourth G t) (ZMod 3)) :
    ∃ p : Fin 4 → ZMod 3, (∀ i, p i ≠ 0) ∧ (∑ i, p i) = 0 ∧ ExtFour G t p := by
  obtain ⟨f,nf,hf⟩ := h
  refine ⟨fun i => f (.inr i), fun i => nf _, ?_, fun e => f (.inl e),fun e => nf _, fun v => ?_⟩
  · have h0 := congrFun hf none
    simpa [boundary_apply,fourth,Fintype.sum_sum_type] using h0
  · have h0 := congrFun hf (some v)
    simpa [boundary_apply,fourth,Fintype.sum_sum_type,point,Finset.sum_sub_distrib,sub_eq_add_neg,
      add_assoc,add_comm,add_left_comm] using h0

theorem four_extension [Fintype V] (five : FiveFlow) (G : Network V E) (t : Fin 4 → V)
    (strong : Strong G t 5) (p : Fin 4 → ZMod 3)
    (nz : ∀ j, p j ≠ 0) (bal : ∑ j, p j = 0) : ExtFour G t p := by
  let q : Fin 5 → ZMod 3 := ![-p 0,-p 0,p 1,p 2,p 3]
  have hq (j : Fin 5) : q j ≠ 0 := by fin_cases j <;> simp [q,nz]
  have tw : ∀ x : ZMod 3, -x + -x = x := by decide
  have eq : (∑ j, q j) = 0 := by
    simpa [q,Fin.sum_univ_succ,← add_assoc,tw] using bal
  obtain ⟨g,ng,hg⟩ := root_extension five G _ (fifth_strong G t strong) q hq eq
  refine ⟨g,ng,fun v => ?_⟩
  have same : point (t 0) (-p 0) v + point (t 0) (-p 0) v = point (t 0) (p 0) v := by
    unfold point
    split <;> simp [tw]
  have ee : (∑ j, point ((Fin.cons (t 0) t : Fin 5 → V) j) (q j) v) = ∑ j, point (t j) (p j) v := by
    simp [q,Fin.sum_univ_succ,← add_assoc,same]
  rw [← ee]
  exact hg v

end Extension

def paired (G : Network V E) (t : Fin 4 → V) : Network V (E ⊕ Bool) where
  src := Sum.elim G.src (fun b => if b then t 0 else t 2)
  tgt := Sum.elim G.tgt (fun b => if b then t 1 else t 3)

theorem bad_split {a : ℕ} (x y z w : Bool)
    (h : ∀ b, 4 ≤ a + (changeCost x b + (changeCost y b +
      (changeCost z b + changeCost w b))))
    (loss : a + (changeCost x y + changeCost z w) < 4) :
    a ≤ 3 ∧ y = x ∧ w = z ∧ x ≠ z := by
  have h0 := h false
  have h1 := h true
  cases x <;> cases y <;> cases z <;> cases w <;>
    simp [changeCost] at h0 h1 loss ⊢ <;> omega

theorem bad_pair (G : Network V E) (t : Fin 4 → V) (h : Strong G t 4)
    (bad : ¬EdgeConnected (paired G t) 4) :
    ∃ s : V → Bool, cut G s ≤ 3 ∧ s (t 1) = s (t 0) ∧ s (t 3) = s (t 2) ∧ s (t 0) ≠ s (t 2) := by
  unfold EdgeConnected at bad
  push Not at bad
  obtain ⟨s,hs,ht,lt⟩ := bad
  refine ⟨s,bad_split _ _ _ _ ?_ ?_⟩
  · intro b
    simpa [Fin.sum_univ_succ] using h s ⟨hs,ht⟩ b
  · rw [cut,Fintype.sum_sum_type,Fintype.sum_bool] at lt
    exact lt

def cell (s r : V → Bool) (a b : Bool) (v : V) : Bool :=
  decide (s v = a ∧ r v = b)

def seamCount (G : Network V E) (s r : V → Bool) (a : Bool) : ℕ :=
  ∑ e, if s (G.src e) = a ∧ s (G.tgt e) = a
    then changeCost (r (G.src e)) (r (G.tgt e)) else 0

theorem cell_total (G : Network V E) (s r : V → Bool) (a : Bool) :
    cut G (cell s r a true) + cut G (cell s r a false) = cut G s + 2 * seamCount G s r a := by
  simp only [cut,seamCount,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold cell changeCost
  cases a <;> cases s (G.src e) <;> cases s (G.tgt e) <;>
    cases r (G.src e) <;> cases r (G.tgt e) <;> decide

theorem seam_bound (G : Network V E) (s r : V → Bool) :
    seamCount G s r true + seamCount G s r false ≤ cut G r := by
  rw [seamCount,seamCount,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  unfold changeCost
  cases s (G.src e) <;> cases s (G.tgt e) <;>
    cases r (G.src e) <;> cases r (G.tgt e) <;> decide

theorem cell_lower (G : Network V E) (t : Fin 4 → V) (h : Strong G t 4)
    (s r : V → Bool) (sx : s (t 1) = s (t 0)) (sy : s (t 3) = s (t 2))
    (sz : s (t 0) ≠ s (t 2)) (rx : r (t 2) = r (t 0)) (ry : r (t 3) = r (t 1))
    (rz : r (t 0) ≠ r (t 1)) (a b : Bool) : 3 ≤ cut G (cell s r a b) := by
  have chooseSide : ∀ x y z : Bool, x ≠ y → x = z ∨ y = z := by decide
  have s0 := chooseSide _ _ a sz
  have r0 := chooseSide _ _ b rz
  have mixed : Mixed (cell s r a b) := by
    have hx : ∃ i, cell s r a b (t i) = true := by
      simp only [Fin.exists_fin_succ,cell,decide_eq_true_eq]
      grind
    have hy : ∃ i, cell s r a b (t i) = false := by
      simp only [Fin.exists_fin_succ,cell,decide_eq_false_iff_not]
      grind
    exact ⟨hx.imp' t (fun _ hh => hh),hy.imp' t (fun _ hh => hh)⟩
  have hc := h _ mixed false
  have total : (∑ i, changeCost (cell s r a b (t i)) false) = 1 := by
    simp [Fin.sum_univ_succ,cell,changeCost,sx,sy,rx,ry]
    grind
  omega

theorem two_pairings (G : Network V E) (t : Fin 4 → V) (h : Strong G t 4) :
    EdgeConnected (paired G t) 4 ∨ EdgeConnected (paired G ![t 0,t 2,t 1,t 3]) 4 := by
  by_contra! bad
  obtain ⟨s,hs,sx,sy,sz⟩ := bad_pair G t h bad.1
  have h' : Strong G ![t 0,t 2,t 1,t 3] 4 := by
    intro r hr b
    have le := h r hr b
    simp [Fin.sum_univ_succ] at le ⊢
    omega
  obtain ⟨r,hr,rx,ry,rz⟩ := bad_pair G _ h' bad.2
  have cells := cell_lower G t h s r sx sy sz rx ry rz
  have count (a : Bool) : 2 ≤ seamCount G s r a := by
    have := cell_total G s r a
    have := cells a false
    have := cells a true
    omega
  have := seam_bound G s r
  have := count false
  have := count true
  omega

variable [DecidableEq V]

theorem paired_ports (G : Network V E) (t : Fin 4 → V) (h : HasFlow (paired G t) (ZMod 3)) :
    ∃ p : Fin 4 → ZMod 3, (∀ i, p i ≠ 0) ∧ (∑ i, p i) = 0 ∧ ExtFour G t p := by
  obtain ⟨f,nf,hf⟩ := h
  let p := ![f (.inr true),-f (.inr true),f (.inr false),-f (.inr false)]
  refine ⟨p,?_,?_,fun e => f (.inl e),fun e => nf _, fun v => ?_⟩
  · intro i
    fin_cases i <;> simp [p,nf]
  · simp [p,Fin.sum_univ_succ]
  · have hv := congrFun hf v
    rw [boundary_apply,Fintype.sum_sum_type,Fintype.sum_bool] at hv
    rw [boundary_apply]
    have neg (u : V) (a : ZMod 3) :
        (if u = v then -a else 0) = -(if u = v then a else 0) := by split <;> simp
    have he : boundary G (fun e => f (.inl e)) v +
        (point (t 0) (f (.inr true)) v - point (t 1) (f (.inr true)) v +
        (point (t 2) (f (.inr false)) v - point (t 3) (f (.inr false)) v)) = 0 := by
      simp [boundary_apply,paired,point] at hv ⊢
      exact hv
    simpa [boundary_apply,point,p,Fin.sum_univ_succ,neg,sub_eq_add_neg,add_assoc] using he

theorem reduced_ports (G : Network V E) (t : Fin 4 → V) (h : Strong G t 4)
    (solve : ∀ H : Network V (E ⊕ Bool), EdgeConnected H 4 → HasFlow H (ZMod 3)) :
    ∃ p : Fin 4 → ZMod 3, (∀ i, p i ≠ 0) ∧ (∑ i, p i) = 0 ∧ ExtFour G t p := by
  rcases two_pairings G t h with h1 | h2
  · exact paired_ports G _ (solve _ h1)
  obtain ⟨p,np,bp,g,ng,hg⟩ := paired_ports G _ (solve _ h2)
  refine ⟨![p 0,p 2,p 1,p 3],?_,?_,g,ng,fun v => ?_⟩
  · intro i
    fin_cases i <;> simp [np]
  · simp [Fin.sum_univ_succ] at bp ⊢
    rwa [add_left_comm (p 2)]
  · specialize hg v
    simp [Fin.sum_univ_succ] at hg ⊢
    rwa [add_left_comm (point (t 1) (p 2) v)]


end Tfb.Kochol
