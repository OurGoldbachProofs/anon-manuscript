module

public import HadwigerSevenColoringAndMinorSystems.HscOdd

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace HadwigerSevenColoringAndMinorSystems

/-- Third power of the eleven-cycle, labeled from zero. -/
def cycleAdj (i j : Fin 11) : Prop :=
  i ≠ j ∧ (i.val + 8 ≤ j.val ∨ j.val + 8 ≤ i.val ∨
    (i.val ≤ j.val + 3 ∧ j.val ≤ i.val + 3))

instance cycleAdjTest : DecidableRel cycleAdj := fun i j => by unfold cycleAdj; infer_instance

def cyclePower : SimpleGraph (Fin 11) where
  Adj := cycleAdj
  symm := ⟨by intro i j h; unfold cycleAdj at *; omega⟩
  loopless := ⟨fun _ e => e.1 rfl⟩

instance cycleTest : DecidableRel cyclePower.Adj := cycleAdjTest

theorem cycle_regular : ∀ i, (near cyclePower Finset.univ i).card = 6 := by decide +kernel

theorem cycle_alpha (I : Finset (Fin 11)) (h : Stable cyclePower I) : I.card ≤ 2 := by
  by_contra! bad
  obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := Finset.two_lt_card.mp bad
  have u : ¬cycleAdj a b := h a ha b hb
  have v : ¬cycleAdj a c := h a ha c hc
  have w : ¬cycleAdj b c := h b hb c hc
  unfold cycleAdj at u v w
  omega

def sixTable (i : Fin 11) : Fin 6 :=
  if i.val < 6 then ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩ else
    ⟨i.val - 6, by omega⟩

theorem cycle_chromatic : cyclePower.Colorable 6 ∧ ¬cyclePower.Colorable 5 := by
  have good : ∀ i j, cycleAdj i j → sixTable i ≠ sixTable j := by decide +kernel
  refine ⟨⟨SimpleGraph.Coloring.mk sixTable (fun {i j} => good i j)⟩, ?_⟩
  intro h
  have bad := alpha_two_floor h cycle_alpha
  rw [Fintype.card_fin] at bad
  omega

def fiveTable (d i : Fin 11) : Fin 5 :=
  if d = 1 then [0,0,1,2,3,0,4,1,2,3,4].getD i.val 0
  else if d = 2 then [0,1,0,2,3,1,4,0,2,3,4].getD i.val 0
  else [0,1,2,0,3,1,4,0,2,3,4].getD i.val 0

def rotateBack (a x : Fin 11) : Fin 11 := x - a

theorem rotate_edge : ∀ a x y, cycleAdj x y → cycleAdj (rotateBack a x) (rotateBack a y) := by
  decide +kernel

theorem orient_edge : ∀ x y, cycleAdj x y →
    (rotateBack x y).val ≤ 3 ∨ (rotateBack y x).val ≤ 3 := by decide +kernel

theorem edge_tables : ∀ d : Fin 11, d ≠ 0 → d.val ≤ 3 → ∀ i j, cycleAdj i j →
    fiveTable d i = fiveTable d j → (i = 0 ∧ j = d) ∨ (i = d ∧ j = 0) := by decide +kernel

theorem missing_edge_five (H : SimpleGraph (Fin 11)) (le : H ≤ cyclePower)
    (a b : Fin 11) (miss : ¬H.Adj a b) (diff : a ≠ b) (short : (rotateBack a b).val ≤ 3) :
    H.Colorable 5 := by
  have inj : Function.Injective (rotateBack a) := by
    intro x y h
    exact (sub_add_cancel x a).symm.trans ((congrArg (fun z => z + a) h).trans (sub_add_cancel y a))
  have zero : rotateBack a a = 0 := sub_self a
  have nz : rotateBack a b ≠ 0 := fun eq => diff (inj (zero.trans eq.symm))
  refine ⟨SimpleGraph.Coloring.mk (fun i => fiveTable (rotateBack a b) (rotateBack a i)) ?_⟩
  intro x y e eq
  rcases edge_tables _ nz short _ _ (rotate_edge a x y (le e)) eq with ⟨u,v⟩ | ⟨u,v⟩
  · have xa := inj (u.trans zero.symm)
    have yb := inj v
    exact miss (xa ▸ yb ▸ e)
  have xb := inj u
  have ya := inj (v.trans zero.symm)
  exact miss (ya ▸ xb ▸ e.symm)

theorem cycle_critical (H : SimpleGraph (Fin 11)) (h : H < cyclePower) : H.Colorable 5 := by
  have fail : ¬cyclePower ≤ H := h.2
  rw [SimpleGraph.le_iff_adj] at fail
  push Not at fail
  obtain ⟨x,y,xy,absent⟩ := fail
  rcases orient_edge x y xy with a | b
  · exact missing_edge_five H h.1 x y absent xy.ne a
  exact missing_edge_five H h.1 y x (fun e => absent e.symm) xy.ne' b

def exterior (i : Fin 11) : Fin 6 := [0,0,1,2,3,0,1,2,3,4,5].getD i.val 0

theorem exterior_proper : ∀ x y, x ≠ 0 → y ≠ 0 → cycleAdj x y → exterior x ≠ exterior y := by
  decide +kernel

theorem exterior_full : ∀ c : Fin 6, ∃ v, cycleAdj 0 v ∧ exterior v = c := by decide +kernel

/-- A component switch on colors zero and three cannot separate neighbors one and eight. -/
theorem linked_pair (P : Fin 11 → Prop)
    (step : ∀ i j, i ≠ 0 → j ≠ 0 → cycleAdj i j →
      (exterior i = 0 ∨ exterior i = 3) → (exterior j = 0 ∨ exterior j = 3) → P i → P j)
    (start : P 1) :
    cycleAdj 0 1 ∧ cycleAdj 0 8 ∧ ¬cycleAdj 1 8 ∧ P 8 := by
  have a := step 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) start
  have b := step 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) a
  exact ⟨by decide, by decide, by decide,
    step 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) b⟩

theorem singleton_lists_block :
    ¬∃ a b c d : Fin 6, a = 5 ∧ b = 5 ∧ c = 5 ∧ d = 5 ∧ a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a := by
  rintro ⟨_,_,_,_,rfl,rfl,rfl,rfl,ne,_⟩
  exact ne rfl

end HadwigerSevenColoringAndMinorSystems
