import TutteFlowBoundaryPotentialSystems.TfbFourPorts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb.Kochol

variable {V E : Type} [Fintype E]

abbrev Side (s : V → Bool) (b : Bool) := {v // s v = b}
abbrev Cross (G : Network V E) (s : V → Bool) := {e // s (G.src e) ≠ s (G.tgt e)}
abbrev Inner (G : Network V E) (s : V → Bool) (b : Bool) :=
  {e // s (G.src e) = b ∧ s (G.tgt e) = b}

variable (G : Network V E) (s : V → Bool) (σ : Fin 4 ≃ Cross G s)

def inside (b : Bool) : Network (Side s b) (Inner G s b) where
  src e := ⟨G.src e.val,e.property.1⟩
  tgt e := ⟨G.tgt e.val,e.property.2⟩

theorem otherSide : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide

def term (b : Bool) (i : Fin 4) : Side s b :=
  if h : s (G.src (σ i)) = b then ⟨_,h⟩ else
    ⟨G.tgt (σ i), otherSide _ _ _ (σ i).property h⟩

theorem split_sum {A : Type} [AddCommMonoid A] (f : E → A) :
    ∑ e, f e = (∑ e : Inner G s true, f e) + (∑ e : Inner G s false, f e) + ∑ i, f (σ i) := by
  rw [Equiv.sum_comp σ (fun e => f e)]
  have sub (p : E → Prop) [DecidablePred p] :
      (∑ e : {e // p e}, f e) = ∑ e, if p e then f e else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) f).symm
  unfold Inner Cross
  rw [sub,sub,sub,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases s (G.src e) <;> cases s (G.tgt e) <;> simp

def extendSide (b : Bool) (r : Side s b → Bool) (z : Bool) (v : V) :=
  if h : s v = b then r ⟨v,h⟩ else z

theorem split_cut (b : Bool) (r : Side s b → Bool) (z : Bool) :
    cut G (extendSide s b r z) = cut (inside G s b) r +
      ∑ j, changeCost (r (term G s σ b j)) z := by
  rw [cut,split_sum G s σ]
  congr 1
  · cases b
    · have zz : (∑ e : Inner G s true, if extendSide s false r z (G.src e) =
          extendSide s false r z (G.tgt e) then 0 else 1) = 0 :=
        Finset.sum_eq_zero fun e _ => by simp [extendSide,e.property.1,e.property.2]
      rw [zz,zero_add,cut]
      exact Fintype.sum_congr _ _ fun e => by simp [inside,extendSide,e.property.1,e.property.2]; rfl
    · have zz : (∑ e : Inner G s false, if extendSide s true r z (G.src e) =
          extendSide s true r z (G.tgt e) then 0 else 1) = 0 :=
        Finset.sum_eq_zero fun e _ => by simp [extendSide,e.property.1,e.property.2]
      rw [zz,add_zero,cut]
      exact Fintype.sum_congr _ _ fun e => by simp [inside,extendSide,e.property.1,e.property.2]; rfl
  · apply Fintype.sum_congr
    intro j
    have ne := (σ j).property
    by_cases he : s (G.src (σ j)) = b
    · have h : s (G.tgt (σ j)) ≠ b := by grind
      simp [changeCost,term,extendSide,he,h]
    · have h : s (G.tgt (σ j)) = b := otherSide _ _ _ ne he
      simp [changeCost,term,extendSide,he,h,eq_comm]

variable [DecidableEq V]

def join (f : Inner G s true → ZMod 3) (g : Inner G s false → ZMod 3)
    (p : Fin 4 → ZMod 3) (e : E) : ZMod 3 :=
  if h : s (G.src e) ≠ s (G.tgt e) then
    if s (G.src e) then -p (σ.symm ⟨e,h⟩) else p (σ.symm ⟨e,h⟩)
  else if a : s (G.src e) = true then f ⟨e,a,by grind⟩ else g ⟨e,by grind⟩

theorem join_rows (f : Inner G s true → ZMod 3) (g : Inner G s false → ZMod 3)
    (p : Fin 4 → ZMod 3) (v : V) :
    let u := join G s σ f g p
    boundary G u v =
      (if h : s v = true then boundary (inside G s true) f ⟨v,h⟩ +
        ∑ j, point (term G s σ true j) ((-p) j) ⟨v,h⟩
       else boundary (inside G s false) g ⟨v,by simp_all⟩ +
        ∑ j, point (term G s σ false j) (p j) ⟨v,by simp_all⟩) := by
  dsimp only
  rw [boundary_apply,split_sum G s σ]
  split
  · rename_i hv
    have zz (e : Inner G s false) : G.src e ≠ v ∧ G.tgt e ≠ v := by
      have := e.property; grind
    simp only [boundary_apply,(zz _).1,(zz _).2,↓reduceIte,sub_self,
      Finset.sum_const_zero,add_zero]
    congr 1
    · apply Fintype.sum_congr
      intro e
      simp [inside,join,e.property.1,e.property.2,Subtype.ext_iff]
    · apply Fintype.sum_congr
      intro j
      have ne := (σ j).property
      by_cases a : s (G.src (σ j)) = true
      · have hh : G.tgt (σ j) ≠ v := by grind
        have hb : s (G.tgt (σ j)) = false := by grind
        simp [join,hb,a,hh,point,term,Subtype.ext_iff]
      · have hh : G.src (σ j) ≠ v := by grind
        by_cases ht : G.tgt (σ j) = v <;> simp [join,hv,a,hh,ht,point,term,Subtype.ext_iff]
  · rename_i hv
    have zz (e : Inner G s true) : G.src e ≠ v ∧ G.tgt e ≠ v := by
      have := e.property; grind
    simp only [boundary_apply,(zz _).1,(zz _).2,↓reduceIte,sub_self,
      Finset.sum_const_zero,zero_add]
    congr 1
    · apply Fintype.sum_congr
      intro e
      simp [inside,join,e.property.1,e.property.2,Subtype.ext_iff]
    · apply Fintype.sum_congr
      intro j
      have ne := (σ j).property
      by_cases a : s (G.src (σ j)) = true
      · have hh : G.src (σ j) ≠ v := by grind
        by_cases ht : G.tgt (σ j) = v <;> simp [join,hv,a,hh,ht,point,term,Subtype.ext_iff]
      · have hh : G.tgt (σ j) ≠ v := by grind
        have hb : s (G.tgt (σ j)) = true := by grind
        simp [join,hb,a,hh,point,term,Subtype.ext_iff]

theorem combine (p : Fin 4 → ZMod 3) (nz : ∀ i, p i ≠ 0)
    (l : ExtFour (inside G s true) (term G s σ true) (-p))
    (r : ExtFour (inside G s false) (term G s σ false) p) : HasFlow G (ZMod 3) := by
  obtain ⟨f,nf,hf⟩ := l
  obtain ⟨g,ng,hg⟩ := r
  refine ⟨join G s σ f g p, ?_, ?_⟩
  · intro e
    unfold join
    split_ifs <;> simp [nz,nf,ng]
  · funext v
    rw [join_rows]
    split
    · exact hf _
    · exact hg _


end Tfb.Kochol
