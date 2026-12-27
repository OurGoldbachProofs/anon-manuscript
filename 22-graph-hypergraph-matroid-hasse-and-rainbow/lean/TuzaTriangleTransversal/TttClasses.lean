import TuzaTriangleTransversal.TttRyser
import TuzaTriangleTransversal.TttGeneral
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

def fourth (a b : Fin 4) : Fin 3 := ⟨(a.xor b).val % 3, Nat.mod_lt _ (by decide)⟩

theorem fourth_symm : ∀ a b : Fin 4, fourth a b = fourth b a := by decide

theorem fourth_all : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → ∀ i : Fin 3,
    fourth a b = i ∨ fourth a c = i ∨ fourth b c = i := by decide

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

theorem four_colorable (h : G.Colorable 4) :
    tau (graphFamily G) ≤ 2 * nu (graphFamily G) := by
  obtain ⟨χ⟩ := h
  let f : Edge V → Fin 3 := Sym2.lift ⟨fun a b => fourth (χ a) (χ b),
    fun _ _ => fourth_symm ..⟩
  apply rainbow_tuza _ f
  intro t ht
  refine ⟨(graph_tri G t ht).size,?_⟩
  obtain ⟨x,y,z,h₁,h₂,h₃,rfl⟩ := mem_graphFamily.mp ht
  intro i
  rcases fourth_all _ _ _ (χ.valid h₁) (χ.valid h₂) (χ.valid h₃) i with h|h|h
  · exact ⟨s(x,y),by simp [face],h⟩
  · exact ⟨s(x,z),by simp [face],h⟩
  · exact ⟨s(y,z),by simp [face],h⟩

theorem tripartite (h : G.Colorable 3) :
    tau (graphFamily G) ≤ 2 * nu (graphFamily G) :=
  four_colorable (h.mono (by decide))

def Degenerate (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, ∃ D : Finset V,
    D.card ≤ k ∧ ∀ y ∈ S, G.Adj v y → y ∈ D

omit [Fintype V] in
theorem three_colors_on (h : Degenerate G 3) (S : Finset V) :
    ∃ χ : V → Fin 4, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → χ x ≠ χ y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · exact ⟨fun _ => 0,by simp⟩
    obtain ⟨v,hv,D,hd,hs⟩ := h S hn
    obtain ⟨f,hf⟩ := ih _ (Finset.erase_ssubset hv)
    have hc : (D.image f).card < (Finset.univ : Finset (Fin 4)).card :=
      (Finset.card_image_le.trans hd).trans_lt (by simp)
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    refine ⟨fun x => if x = v then i else f x,?_⟩
    intro x hx y hy ha
    dsimp only
    by_cases h₁ : x = v
    · subst x
      rw [ite_eq_left rfl,ite_eq_right ha.ne.symm]
      exact fun e => hi (Finset.mem_image.mpr ⟨y,hs y hy ha,e.symm⟩)
    rw [ite_eq_right h₁]
    by_cases h₂ : y = v
    · subst y
      rw [ite_eq_left rfl]
      exact fun e => hi (Finset.mem_image.mpr ⟨x,hs x hx ha.symm,e⟩)
    rw [ite_eq_right h₂]
    exact hf x (Finset.mem_erase.mpr ⟨h₁,hx⟩) y (Finset.mem_erase.mpr ⟨h₂,hy⟩) ha

theorem three_degenerate (h : Degenerate G 3) :
    tau (graphFamily G) ≤ 2 * nu (graphFamily G) := by
  obtain ⟨f,hf⟩ := three_colors_on h Finset.univ
  exact four_colorable ⟨SimpleGraph.Coloring.mk f
    (fun {x y} ha => hf x (Finset.mem_univ _) y (Finset.mem_univ _) ha)⟩

theorem two_degenerate (h : Degenerate G 2) :
    tau (graphFamily G) ≤ 2 * nu (graphFamily G) := by
  apply three_degenerate
  intro S hs
  obtain ⟨v,hv,D,hd,he⟩ := h S hs
  exact ⟨v,hv,D,by omega,he⟩

variable {F : Family (Edge V)}

omit [Fintype V] in
theorem peel (hf : Triangles F)
    (h : ∀ H ⊆ F, H.Nonempty → ∃ t ∈ H, ∃ e ∈ t, ∀ u ∈ H, e ∈ u → u = t) :
    tau F ≤ 2 * nu F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|hn
    · exact (cover_le (show Hits (∅ : Finset (Edge V)) ∅ by simp [Hits])).trans (by simp)
    obtain ⟨t,ht,e,he,hp⟩ := h F (Finset.Subset.refl _) hn
    have hc : (t.erase e).card = 2 := by rw [Finset.card_erase_of_mem he,(hf t ht).size]
    have eq : rest F (t.erase e) = rest F t := by
      ext u
      rw [mem_rest,mem_rest]
      refine ⟨fun hu => ⟨hu.1,?_⟩, fun hu => ⟨hu.1,hu.2.mono_right (Finset.erase_subset ..)⟩⟩
      rw [Finset.disjoint_left]
      intro x hx hxt
      by_cases hxe : x = e
      · subst x
        have h' := hp u hu.1 hx
        obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (t.erase e).card by omega)
        exact Finset.disjoint_left.mp hu.2 (h'.symm ▸ (Finset.mem_erase.mp hy).2) hy
      · exact Finset.disjoint_left.mp hu.2 hx (Finset.mem_erase.mpr ⟨hxe,hxt⟩)
    have ss : rest F t ⊂ F := (Finset.ssubset_iff_of_subset (rest_sub ..)).mpr
      ⟨t,ht,fun hh => Finset.disjoint_left.mp (mem_rest.mp hh).2 he he⟩
    have ih' := ih _ ss (hf.sub ss.1) (fun H hs => h H (hs.trans ss.1))
    have hc' := cut_le hf.proper (t.erase e)
    rw [eq] at hc'
    have := delete_le hf.proper ht
    omega

omit [Fintype V] in
theorem sparse_edges (E : Finset (Edge V))
    (h : ∀ D ⊆ E, D.Nonempty → ∃ e ∈ D, ((faces D).filter (e ∈ ·)).card ≤ 1) :
    tau (faces E) ≤ 2 * nu (faces E) := by
  apply peel (faces_tri E)
  intro H hs hn
  have sub : supp H ⊆ E := by
    intro e he
    obtain ⟨t,ht,hx⟩ := mem_supp.mp he
    exact (mem_faces.mp (hs ht)).1 hx
  obtain ⟨t,ht⟩ := hn
  obtain ⟨x,hx⟩ := (faces_tri E).proper t (hs ht)
  obtain ⟨e,he,hh⟩ := h _ sub ⟨x,part_supp ht hx⟩
  obtain ⟨u,hu,heu⟩ := mem_supp.mp he
  have lift : ∀ j ∈ H, e ∈ j → j ∈ (faces (supp H)).filter (e ∈ ·) :=
    fun j hj hej => Finset.mem_filter.mpr
      ⟨mem_faces.mpr ⟨part_supp hj,faces_tri E j (hs hj)⟩,hej⟩
  exact ⟨u,hu,e,heu,fun j hj he' => Finset.card_le_one.mp hh j (lift j hj he') u (lift u hu heu)⟩

theorem dense_packing (hf : Triangles F) (h : (supp F).card ≤ 4 * nu F + 1) :
    tau F ≤ 2 * nu F := by
  have := cut hf _ (Finset.Subset.refl _)
  omega

end TuzaTriangleTransversal
