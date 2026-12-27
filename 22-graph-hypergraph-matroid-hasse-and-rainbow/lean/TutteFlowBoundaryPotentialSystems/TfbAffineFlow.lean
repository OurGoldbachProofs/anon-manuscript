import TutteFlowBoundaryPotentialSystems.TfbAffinePlane
import TutteFlowBoundaryPotentialSystems.TfbPatching

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

def DoubleReach {V E : Type} [DecidableEq V] [Fintype E] (G : Network V E) : Prop :=
  ∀ f : V → Bool, (∀ u v, 1 < (spanEdges G {u,v}).card → f u = f v) → ∀ u v, f u = f v

theorem double_fold {V W E : Type} [DecidableEq V] [DecidableEq W] [Fintype E]
    {G : Network V E} (h : DoubleReach G) (p : V → W) (onto : Function.Surjective p) :
    DoubleReach (folded G p) := by
  intro f hf a b
  obtain ⟨x,rfl⟩ := onto a
  obtain ⟨y,rfl⟩ := onto b
  refine h (f ∘ p) ?_ x y
  intro u v huv
  by_cases eq : p u = p v
  · simp [eq]
  apply hf
  refine huv.trans_le (Finset.card_le_card ?_)
  intro e he
  rw [spanEdges, Finset.mem_filter] at he ⊢
  simp only [folded, Function.comp_apply, Finset.mem_insert, Finset.mem_singleton] at he ⊢
  grind

theorem double_connected {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (h : DoubleReach G) : GroupConnected G (ZMod 3) := by
  have aux : ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (J : Network W E),
      Fintype.card W = n → DoubleReach J → GroupConnected J (ZMod 3) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ _ J order hj
      by_cases tiny : Fintype.card W ≤ 1
      · exact tiny_connected J tiny
      obtain ⟨x,_,y,_,ne⟩ := Finset.one_lt_card.mp
        (show 1 < (Finset.univ : Finset W).card by rw [Finset.card_univ]; omega)
      have somePair : ∃ a b, 1 < (spanEdges J {a,b}).card := by
        by_contra! no
        have bad := hj (fun w => decide (w = y))
          (fun u v e => ((no u v).not_gt e).elim) x y
        simp [ne] at bad
      obtain ⟨a,b,hp⟩ := somePair
      have poss := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hp)
      have two := span_two poss
      have ab : a ≠ b := by
        intro e
        simp [e] at two
      have lt := fold_smaller a two
      rw [order] at lt
      exact repair_fold (a := a) (by simp) (parallel_solid ab hp)
        (ih _ lt _ rfl (double_fold hj _ (fold_onto _ _)))
  exact aux _ G rfl h

namespace Plane

def chosen : Fin 5 → Colour → Point × Point :=
  ![![(0,1),(5,4),(8,9),(13,14)],
    ![(4,8),(1,5),(2,6),(3,7)],
    ![(10,15),(14,11),(7,2),(9,3)],
    ![(6,13),(12,10),(2,4),(3,5)],
    ![(0,7),(1,6),(11,12),(3,4)]]

def paired : Network Point Line where
  src l := (chosen (direction l.1) l.2).1
  tgt l := (chosen (direction l.1) l.2).2

theorem chosen_spec : ∀ i : Fin 5, ∀ c : Colour,
    pencil i (chosen i c).1 = c ∧ pencil i (chosen i c).2 = c ∧
      (chosen i c).1 ≠ (chosen i c).2 := by decide +kernel

theorem valid (l : Line) :
    paired.src l ∈ members l ∧ paired.tgt l ∈ members l ∧ paired.src l ≠ paired.tgt l := by
  obtain ⟨hs,ht,ne⟩ := chosen_spec (direction l.1) l.2
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩,ne⟩

def walk : Fin 16 → Point := ![0,1,5,4,8,9,3,7,2,6,13,14,11,12,10,15]

theorem covers_points : ∀ x : Point, ∃ i : Fin 16, walk i = x := by decide +kernel

def step_at : Fin 15 → Fin 5 × Colour :=
  ![(0,0),(1,1),(0,1),(1,0),(0,2),(2,3),(1,3),(2,2),(1,2),(3,0),(0,3),
    (2,1),(4,2),(3,1),(2,0)]

theorem walk_steps : ∀ i : Fin 15, chosen (step_at i).1 (step_at i).2 =
    (walk i.castSucc, walk i.succ) := by decide +kernel

theorem step_double (i : Fin 15) :
    1 < (spanEdges paired {walk i.castSucc, walk i.succ}).card := by
  obtain ⟨a,b,ne,ha,hb⟩ := copies (step_at i).1
  have inside (k : Class) (hk : direction k = (step_at i).1) :
      (k,(step_at i).2) ∈ spanEdges paired {walk i.castSucc,walk i.succ} := by
    have hn := (chosen_spec (step_at i).1 (step_at i).2).2.2
    rw [walk_steps] at hn
    simp [spanEdges, paired, hk, walk_steps, hn]
  exact Finset.one_lt_card.mpr
    ⟨_,inside a ha,_,inside b hb, fun eq => ne (congrArg Prod.fst eq)⟩

theorem paired_connected : GroupConnected paired (ZMod 3) := by
  apply double_connected
  intro f hf a b
  have eq : ∀ i : Fin 16, f (walk i) = f (walk 0) := by
    apply Fin.induction
    · rfl
    · exact fun i h => (hf _ _ (step_double i)).symm.trans h
  obtain ⟨x,rfl⟩ := covers_points a
  obtain ⟨y,rfl⟩ := covers_points b
  exact (eq x).trans (eq y).symm

abbrev Residue := ZMod 3

theorem spares (l : Line) (z : Residue) : ∃ g : Point → Residue,
    g (paired.src l) = 0 ∧ g (paired.tgt l) = 0 ∧
    (∀ x ∈ members l, x ≠ paired.src l → x ≠ paired.tgt l → g x ≠ 0) ∧
    ∑ x ∈ members l, g x = z := by
  obtain ⟨hs,ht,ne⟩ := valid l
  let S := ((members l).erase (paired.src l)).erase (paired.tgt l)
  have ht' := Finset.mem_erase.mpr ⟨ne.symm,ht⟩
  have sz : S.card = 2 := by
    rw [show S = _ from rfl, Finset.card_erase_of_mem ht', Finset.card_erase_of_mem hs, on_line]
  obtain ⟨u,v,uv,e⟩ := Finset.card_eq_two.mp sz
  have hu : u ∈ S := by rw [e]; simp
  have hv : v ∈ S := by rw [e]; simp
  simp only [S, Finset.mem_erase] at hu hv
  obtain ⟨a,b,na,nb,ab⟩ := two_edges_cover z
  let g : Point → Residue := fun x => if x = u then a else if x = v then b else 0
  have gs : g (paired.src l) = 0 := by simp [g,hu.2.1.symm,hv.2.1.symm]
  have gt : g (paired.tgt l) = 0 := by simp [g,hu.1.symm,hv.1.symm]
  refine ⟨g,gs,gt,?_,?_⟩
  · intro x hx ns nt
    have him : x ∈ S := Finset.mem_erase.mpr ⟨nt,Finset.mem_erase.mpr ⟨ns,hx⟩⟩
    rw [e, Finset.mem_insert, Finset.mem_singleton] at him
    rcases him with rfl | rfl <;> simp [g,uv.symm,na,nb]
  · rw [← Finset.add_sum_erase _ _ hs, ← Finset.add_sum_erase _ _ ht', gs, gt,
        zero_add, zero_add]
    change ∑ x ∈ S, g x = z
    rw [e, Finset.sum_pair uv]
    simp [g,uv.symm,ab]

def liftLabel (g : Line → Point → Residue) (e : Flag) : Residue := g (e.1,tag e.1 e.2) e.2

theorem sum_labels (g : Line → Point → Residue) :
    (∑ x, ∑ i, liftLabel g (i,x)) = ∑ l, ∑ x ∈ members l, g l x := by
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_fiberwise Finset.univ (tag i)]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro x hx
  simp [liftLabel, (Finset.mem_filter.mp hx).2]

theorem at_point (g : Line → Point → Residue) (x : Point) :
    boundary incidence (liftLabel g) (.inl x) = ∑ i, liftLabel g (i,x) := by
  rw [boundary_apply, Fintype.sum_prod_type]
  simp [incidence]

theorem at_line (g : Line → Point → Residue) (l : Line) :
    boundary incidence (liftLabel g) (.inr l) = -(∑ x ∈ members l, g l x) := by
  rcases l with ⟨i,c⟩
  rw [boundary_apply, Fintype.sum_prod_type]
  simp only [incidence, reduceCtorEq, ite_false, zero_sub, Finset.sum_neg_distrib]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ h => by simp [h])]
  simp [members, Finset.sum_filter, liftLabel]
  apply Finset.sum_congr rfl
  intro x _
  split
  · rw [‹tag i x = c›]
  · rfl

def signal (t : Line → Residue) (l : Line) : Point → Residue := col (edge paired l) (t l)

theorem signal_point (t : Line → Residue) (x : Point) :
    (∑ i, liftLabel (signal t) (i,x)) = boundary paired t x := by
  rw [boundary, Finset.sum_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  symm
  apply Finset.sum_eq_single_of_mem (tag i x) (Finset.mem_univ _)
  intro c _ ne
  obtain ⟨h₁,h₂,_⟩ := valid (i,c)
  have ns : paired.src (i,c) ≠ x := by
    intro e
    rw [e] at h₁
    exact ne (Finset.mem_filter.mp h₁).2.symm
  have nt : paired.tgt (i,c) ≠ x := by
    intro e
    rw [e] at h₂
    exact ne (Finset.mem_filter.mp h₂).2.symm
  simp [col,edge,point,ns,nt]

theorem signal_line (t : Line → Residue) (l : Line) :
    (∑ x ∈ members l, signal t l x) = 0 := by
  simp [signal,col,edge,point,Finset.sum_sub_distrib,(valid l).1,(valid l).2.1]

theorem all_prescriptions : GroupConnected incidence (ZMod 3) := by
  intro b hb
  choose g hg using fun l => spares l (-b (.inr l))
  let r : Point → Residue := fun x => b (.inl x) - ∑ i, liftLabel g (i,x)
  have hr : ∑ x, r x = 0 := by
    rw [Fintype.sum_sum_type] at hb
    unfold r
    rw [Finset.sum_sub_distrib,sum_labels]
    simp only [fun l => (hg l).2.2.2,Finset.sum_neg_distrib,sub_neg_eq_add]
    exact hb
  obtain ⟨t,nt,et⟩ := paired_connected r hr
  refine ⟨liftLabel g + liftLabel (signal t), ?_, ?_⟩
  · rintro ⟨i,x⟩
    let l := (i, tag i x)
    change g l x + signal t l x ≠ 0
    have hl : x ∈ members l := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    by_cases hs : paired.src l = x
    · rw [← hs, (hg l).1]
      simp [signal,col,point,edge,(valid l).2.2.symm,nt l]
    by_cases ht : paired.tgt l = x
    · rw [← ht, (hg l).2.1]
      simp [signal,col,point,edge,(valid l).2.2,nt l]
    · simpa [signal,col,point,edge,hs,ht] using (hg l).2.2.1 x hl (Ne.symm hs) (Ne.symm ht)
  · rw [boundary_add]
    funext v
    rcases v with x | l
    · rw [Pi.add_apply, at_point, at_point, signal_point, et]
      unfold r
      abel
    · rw [Pi.add_apply, at_line, at_line, signal_line, (hg l).2.2.2]
      simp

end Plane

end Tfb
