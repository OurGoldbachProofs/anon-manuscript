import TutteFlowBoundaryPotentialSystems.TfbShoreDefs
import TutteFlowBoundaryPotentialSystems.TfbPairDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb.Block

variable {V E : Type}

theorem from_two [DecidableEq E] {A B C : Finset E} (h : A ⊆ B ∪ C) :
    A.card ≤ B.card + C.card := (Finset.card_le_card h).trans (Finset.card_union_le _ _)

variable [DecidableEq V] [Fintype E]
  {G : Network V E} {X : Finset V} {K : ℕ}

theorem inner {e : E} {S : Finset V} : e ∈ spanEdges G S ↔
    G.src e ∈ S ∧ G.tgt e ∈ S ∧ G.src e ≠ G.tgt e := by simp [spanEdges]

theorem border {e : E} {S : Finset V} :
    e ∈ rim G S ↔ ¬(G.src e ∈ S ↔ G.tgt e ∈ S) := by simp [rim]

theorem inner_mono {A B : Finset V} (h : A ⊆ B) : spanEdges G A ⊆ spanEdges G B :=
  fun _ he => inner.mpr ⟨h (inner.mp he).1, h (inner.mp he).2.1, (inner.mp he).2.2⟩

theorem apart {S : Finset V} (h : ¬(spanEdges G S).Nonempty)
    {v : V} (hv : v ∈ S) : rim G {v} ⊆ rim G S := by
  intro e he
  simp only [border, Finset.mem_singleton] at he ⊢
  intro eq
  apply h
  refine ⟨e, inner.mpr ?_⟩
  grind

variable [Fintype V]

variable [DecidableEq E]

structure Region (G : Network V E) (X : Finset V) (K : ℕ) : Prop where
  thin : Thin G
  size : 4 ≤ X.card
  mind : ∀ v ∈ X, 4 ≤ deg G v
  out : (rim G X).card ≤ 5
  large : ∀ S ⊂ X, (spanEdges G S).Nonempty → (spanEdges G Sᶜ \ spanEdges G Xᶜ).Nonempty →
    K ≤ (rim G S).card
  level : 14 ≤ K

theorem pair_complement (R : Region G X K) {u v : V} (hu : u ∈ X) (hv : v ∈ X) :
    (spanEdges G ({u,v} : Finset V)ᶜ \ spanEdges G Xᶜ).Nonempty := by
  by_contra h
  have small : ({u,v} : Finset V).card ≤ 2 := by
    simpa using Finset.card_insert_le u ({v} : Finset V)
  have lt := R.size
  have sub : ({u,v} : Finset V) ⊆ X := by simp [Finset.insert_subset_iff,hu,hv]
  obtain ⟨w, hw, hn⟩ := (Finset.ssubset_iff_of_subset sub).mp
      ⟨sub, fun h => by have := Finset.card_le_card h; omega⟩
  have le : rim G {w} ⊆ spanEdges G {w,u} ∪ spanEdges G {w,v} := by
    intro e he
    have a : e ∉ spanEdges G ({u,v} : Finset V)ᶜ \ spanEdges G Xᶜ := fun m => h ⟨e,m⟩
    simp only [border, Finset.mem_union, inner, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_compl, Finset.mem_sdiff] at he a hn ⊢
    grind
  have := from_two le
  have lo := R.mind w hw
  unfold deg at lo
  have := R.thin w v
  have := R.thin w u
  omega

theorem pair_total (R : Region G X K) {e : E} (he : e ∈ spanEdges G X) :
    K + 2 ≤ deg G (G.src e) + deg G (G.tgt e) := by
  obtain ⟨hs,ht,ne⟩ := inner.mp he
  let a := G.src e
  let b := G.tgt e
  have small : ({a,b} : Finset V).card ≤ 2 := by
    simpa using Finset.card_insert_le a ({b} : Finset V)
  have sub : ({a,b} : Finset V) ⊂ X := ⟨by simp [Finset.insert_subset_iff,a,b,hs,ht], fun h => by
    have := Finset.card_le_card h; have := R.size; omega⟩
  have big := R.large _ sub ⟨e, inner.mpr (by simp [a,b,ne])⟩ (pair_complement R hs ht)
  have inc : rim G {a,b} ⊆ (rim G {a}).erase e ∪ (rim G {b}).erase e := by
    intro j hj
    simp only [border, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton, a, b] at hj ⊢
    grind
  have l := from_two inc
  have ha : e ∈ rim G {a} := by simp [border, a, Ne.symm ne]
  have hb : e ∈ rim G {b} := by simp [border, b, ne]
  rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb] at l
  have := Finset.card_pos.mpr ⟨e,ha⟩
  have := Finset.card_pos.mpr ⟨e,hb⟩
  change K + 2 ≤ (rim G {a}).card + (rim G {b}).card
  omega

theorem erase_has_edge (R : Region G X K) {u : V} (hu : u ∈ X) :
    (spanEdges G (X.erase u)).Nonempty := by
  by_contra h
  have sz : 1 < (X.erase u).card := by
    rw [Finset.card_erase_of_mem hu]
    have := R.size
    omega
  obtain ⟨v,hv,w,hw,ne⟩ := Finset.one_lt_card.mp sz
  have both : Disjoint (rim G {v}) (rim G {w}) := by
    rw [Finset.disjoint_left]
    intro e he hf
    have := apart h hv he
    simp only [border, Finset.mem_singleton] at he hf this
    grind
  have inc : rim G {v} ∪ rim G {w} ⊆ rim G X ∪ (spanEdges G {u,v} ∪ spanEdges G {u,w}) := by
    intro e he
    have a : e ∈ rim G (X.erase u) := (Finset.mem_union.mp he).elim (fun m => apart h hv m) (fun m => apart h hw m)
    simp only [border, Finset.mem_union, inner, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_singleton] at he a hv hw ⊢
    grind
  have le := from_two inc
  rw [Finset.card_union_of_disjoint both] at le
  have dv := R.mind v (Finset.mem_erase.mp hv).2
  have dw := R.mind w (Finset.mem_erase.mp hw).2
  unfold deg at dv dw
  have := R.thin u v
  have := R.thin u w
  have := Finset.card_union_le (spanEdges G {u,v}) (spanEdges G {u,w})
  have := R.out
  omega

theorem root_total (R : Region G X K) {e : E} (he : e ∈ rim G X) {v : V}
    (hv : v ∈ X) (hi : e ∈ rim G {v}) : K - 3 ≤ deg G v := by
  have ext : e ∈ spanEdges G (X.erase v)ᶜ \ spanEdges G Xᶜ := by
    simp only [Finset.mem_sdiff,inner,border,Finset.mem_compl,Finset.mem_erase,
      Finset.mem_singleton] at he hi ⊢
    grind
  have big := R.large _ (Finset.erase_ssubset hv) (erase_has_edge R hv) ⟨e,ext⟩
  have inc : rim G (X.erase v) ⊆ (rim G X).erase e ∪ (rim G {v}).erase e := by
    intro j hj
    simp only [border, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at he hi hj ⊢
    grind
  have le := from_two inc
  rw [Finset.card_erase_of_mem he, Finset.card_erase_of_mem hi] at le
  have := R.out
  have := R.level
  unfold deg
  omega

end Tfb.Block
