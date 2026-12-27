import TutteFlowBoundaryPotentialSystems.TfbContraction
import TutteFlowBoundaryPotentialSystems.TfbPotential

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

variable {V W E : Type} [DecidableEq V]

theorem align_parallel (G : Network V E) [Fintype E] {a b : V}
    {e : E} (he : e ∈ spanEdges G {a,b}) (t : ZMod 3) (ht : t ≠ 0) :
    ∃ z : ZMod 3, z ≠ 0 ∧ col (edge G e) z = col (a,b) t := by
  simp only [spanEdges, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at he
  have ort : (G.src e = a ∧ G.tgt e = b) ∨ (G.src e = b ∧ G.tgt e = a) := by grind
  rcases ort with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨t,ht, by simp [edge,h₁,h₂]⟩
  · refine ⟨-t, neg_ne_zero.mpr ht, ?_⟩
    funext v
    simp only [col, edge, h₁, h₂, Pi.sub_apply, point]
    split_ifs <;> abel

section Pair
variable [Fintype V]

theorem pair_demand {a b : V} (hne : a ≠ b) (d : V → ZMod 3)
    (supp : ∀ v, v ∉ ({a,b} : Finset V) → d v = 0) (total : ∑ v, d v = 0) :
    d = col (a,b) (d a) := by
  have eq : d a + d b = 0 := by
    rw [← Finset.sum_pair (f := d) hne]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun v _ hn => supp v hn)).trans total
  funext v
  by_cases va : a = v
  · subst v
    simp [col, point, hne.symm]
  by_cases vb : b = v
  · subst v
    simp [col, point, hne, eq_neg_of_add_eq_zero_right eq]
  · rw [supp v (by simp [Ne.symm va,Ne.symm vb])]
    simp [col, point, va, vb]

variable [Fintype E] [DecidableEq E]

theorem solid_from_subset {G : Network V E} {X : Finset V} (A : Finset E)
    (hsub : A ⊆ spanEdges G X)
    (solve : ∀ b : V → ZMod 3, (∀ v, v ∉ X → b v = 0) → ∑ v, b v = 0 →
      ∃ f : E → ZMod 3, (∀ e ∈ A, f e ≠ 0) ∧ (∑ e ∈ A, col (edge G e) (f e)) = b) :
    Solid G X := by
  intro b hs hz
  let D := spanEdges G X \ A
  let d : V → ZMod 3 := ∑ e ∈ D, col (edge G e) (1 : ZMod 3)
  have hds : ∀ v, v ∉ X → d v = 0 := by
    intro v hv
    simp only [d, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro e he
    obtain ⟨_,ha,hb,_⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1
    have av : G.src e ≠ v := fun eq => hv (eq ▸ ha)
    have bv : G.tgt e ≠ v := fun eq => hv (eq ▸ hb)
    simp [col,edge,point,av,bv]
  have hdz : ∑ v, d v = 0 := by
    simp only [d, Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [col, point, Finset.sum_sub_distrib]
  obtain ⟨f,hn,hf⟩ := solve (b-d) (by
    intro v hv
    simp [hs v hv, hds v hv]) (by simp [Finset.sum_sub_distrib, hz, hdz])
  refine ⟨fun e => if e ∈ A then f e else 1, ?_, ?_⟩
  · intro e _
    by_cases he : e ∈ A
    · simpa only [he, ↓reduceIte] using hn e he
    · simp [he]
  · rw [← Finset.sum_sdiff hsub]
    calc
      _ = d + (∑ e ∈ A, col (edge G e) (f e)) := by
        congr 1
        · apply Finset.sum_congr rfl
          intro e he
          simp [(Finset.mem_sdiff.mp he).2]
        · apply Finset.sum_congr rfl
          intro e he
          simp [he]
      _ = b := by rw [hf]; abel

theorem parallel_solid {G : Network V E} {a b : V} (hab : a ≠ b)
    (h : 1 < (spanEdges G {a,b}).card) : Solid G {a,b} := by
  obtain ⟨e,he,f,hf,hne⟩ := Finset.one_lt_card.mp h
  apply solid_from_subset {e,f} (by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption)
  intro d hs hz
  obtain ⟨t,u,ht,hu,htu⟩ := two_edges_cover (d a)
  obtain ⟨x,hx,ex⟩ := align_parallel G he t ht
  obtain ⟨y,hy,ey⟩ := align_parallel G hf u hu
  refine ⟨fun i => if i = e then x else y, ?_, ?_⟩
  · intro i _
    by_cases hi : i = e <;> simp [hi,hx,hy]
  · rw [Finset.sum_pair hne]
    simp only [hne.symm, ↓reduceIte, ex, ey]
    rw [pair_demand hab d hs hz, ← htu]
    funext v
    simp only [col, point, Pi.sub_apply, Pi.add_apply]
    split_ifs <;> abel

end Pair

variable [Fintype E]

theorem project_boundary [Fintype V] {A : Type} [AddCommGroup A] [DecidableEq W]
    (G : Network V E) (p : V → W) (f : E → A) (w : W) :
    boundary (folded G p) f w = ∑ v with p v = w, boundary G f v := by
  simp only [boundary_apply]
  rw [Finset.sum_comm (s := Finset.univ.filter (fun v : V => p v = w))]
  apply Finset.sum_congr rfl
  intro e _
  simp [Finset.sum_sub_distrib, folded]
  rfl

theorem zero_inside [DecidableEq E] (G : Network V E) (X : Finset V) (a : V) (f : E → ZMod 3) :
    boundary (folded G (foldTo X a)) (fun e => if e ∈ spanEdges G X then 0 else f e) =
      boundary (folded G (foldTo X a)) f := by
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ spanEdges G X
  · obtain ⟨_,hs,ht,_⟩ := Finset.mem_filter.mp he
    simp [col, edge, folded, fold_agree a hs ht]
  · simp [he]

variable [Fintype V]

theorem repair_fold [DecidableEq E] {G : Network V E} {X : Finset V} {a : V} (ha : a ∈ X)
    (inside : Solid G X) (outside : GroupConnected (folded G (foldTo X a)) (ZMod 3)) :
    GroupConnected G (ZMod 3) := by
  intro b hb
  let p := foldTo X a
  let c := fun w => ∑ v with p v = w, b v
  have hc : ∑ w, c w = 0 := (Finset.sum_fiberwise Finset.univ p b).trans hb
  obtain ⟨f,nf,hf⟩ := outside c hc
  let g := fun e => if e ∈ spanEdges G X then (0 : ZMod 3) else f e
  have hg : boundary (folded G p) g = c := (zero_inside G X a f).trans hf
  have supp : ∀ v, v ∉ X → (b - boundary G g) v = 0 := by
    intro v hv
    have eq : (Finset.univ.filter (fun u => p u = p v)) = {v} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact fold_single ha hv u
    have hw := congrFun hg (p v)
    rw [project_boundary] at hw
    unfold c at hw
    rw [eq, Finset.sum_singleton, Finset.sum_singleton] at hw
    simp [hw]
  have total : ∑ v, (b - boundary G g) v = 0 := by
    simp [Finset.sum_sub_distrib, hb, boundary_total]
  obtain ⟨r,nr,hr⟩ := inside _ supp total
  let r' := fun e => if e ∈ spanEdges G X then r e else 0
  have hr' : boundary G r' = b - boundary G g := by
    rw [← hr]
    unfold boundary
    symm
    apply Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _)
    · intro e he
      ext v
      simp [r', (Finset.mem_sdiff.mp he).2, col, point]
    · intro e he
      simp [r', he]
  refine ⟨r' + g, ?_, ?_⟩
  · intro e
    by_cases he : e ∈ spanEdges G X
    · simp [r',g,he,nr e he]
    · simp [r',g,he,nf e]
  · rw [boundary_add, hr', sub_add_cancel]

theorem whole_solid [DecidableEq E] {G : Network V E} (h : Solid G Finset.univ) :
    GroupConnected G (ZMod 3) := by
  intro b hb
  obtain ⟨f,nf,hf⟩ := h b (by simp) hb
  refine ⟨fun e => if e ∈ spanEdges G Finset.univ then f e else 1, ?_, ?_⟩
  · intro e
    by_cases he : e ∈ spanEdges G Finset.univ
    · simp [he,nf e he]
    · simp [he]
  · rw [← hf]
    unfold boundary
    symm
    apply Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _)
    · intro e he
      have hl := (Finset.mem_sdiff.mp he).2
      simp [spanEdges] at hl
      simp [col,edge,hl]
    · intro e he
      simp [he]

theorem tiny_connected (G : Network V E) (h : Fintype.card V ≤ 1) :
    GroupConnected G (ZMod 3) := by
  have ss : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h
  intro b hb
  refine ⟨fun _ => 1, fun _ => one_ne_zero, ?_⟩
  have hb0 : b = 0 := by
    funext v
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)
      (fun w _ hw => (hw (ss.elim w v)).elim)] at hb
    exact hb
  rw [hb0]
  apply Finset.sum_eq_zero
  intro e _
  simp [col,edge,ss.elim (G.src e) (G.tgt e)]

end Tfb
