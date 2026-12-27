import TotalColoringConjecture.TccEvenEdges
import TotalColoringConjecture.TccList
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Acyclic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {V : Type*} [Fintype V] {G J : SimpleGraph V} {k : ℕ} {L : Lists V k}

theorem degDiff (h : J ≤ G) (x : V) : deg (G \ J) x + deg J x = deg G x := by
  classical
  have q : nb (G \ J) x = nb G x \ nb J x := by
    ext y
    simp [memnb,SimpleGraph.sdiff_adj]
  unfold deg
  rw [q,Finset.card_sdiff_add_card_eq_card]
  exact fun _ a => memnb.mpr (h (memnb.mp a))

theorem atLeast {a : ℕ} {s t : Finset ℕ} (h : t.card + a ≤ s.card) :
    a ≤ (s \ t).card := by
  have q := Finset.card_le_card (show s ⊆ (s \ t) ∪ t by
    intro x u; by_cases r : x ∈ t <;> simp [r,u])
  have := Finset.card_union_le (s \ t) t
  omega

theorem restoreLow {S : V → Prop} (p : Stable G S) (d : ∀ x, S x → 2 * deg G x < k)
    (v : V → ℕ) (e : V → V → ℕ) (t : EdgeProper G e)
    (q : ∀ ⦃x y⦄, G.Adj x y → ¬ S x → ¬ S y → v x ≠ v y)
    (u : ∀ ⦃x y⦄, G.Adj x y → ¬ S x → v x ≠ e x y)
    (hv : ∀ x, v x ∈ L.vert x) (he : ∀ ⦃x y⦄, G.Adj x y → e x y ∈ L.edge x y) :
    FromLists G L := by
  classical
  have pick : ∀ x, ∃ c ∈ L.vert x, S x → ∀ y, G.Adj x y → c ≠ v y ∧ c ≠ e x y := by
    intro x
    by_cases a : S x
    · obtain ⟨c,m,r⟩ := chooseOutside (L.vert x) ((nb G x).image v ∪ (nb G x).image (e x))
        (lt_of_le_of_lt (Finset.card_union_le _ _) (lt_of_le_of_lt
          (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
          (by rw [← two_mul]; exact (d x a).trans_le (L.vs x))))
      exact ⟨c,m,fun _ y b =>
        ⟨fun z => r (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y,memnb.mpr b,z.symm⟩)),
          fun z => r (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,memnb.mpr b,z.symm⟩))⟩⟩
    exact ⟨v x,hv x,fun j => (a j).elim⟩
  choose w hw using pick
  refine ⟨fun x => if S x then w x else v x,e,⟨t.sym,?_,?_,t.inj⟩,?_,he⟩
  · intro x y a
    by_cases j : S x
    · simpa [j,p a j] using ((hw x).2 j y a).1
    by_cases l : S y
    · simpa [j,l] using ((hw y).2 l x a.symm).1.symm
    simpa [j,l] using q a j l
  · intro x y a
    split
    · exact ((hw x).2 (by assumption) y a).2
    · exact u a (by assumption)
  intro x
  dsimp only
  split
  · exact (hw x).1
  · exact hv x

theorem alternate {S : V → Prop} (sub : J ≤ G) (p : Stable G S)
    (d : ∀ x, S x → 2 * deg G x < k)
    (side : ∀ ⦃x y⦄, J.Adj x y → (S x ∧ ¬ S y) ∨ (¬ S x ∧ S y))
    (cy : ∀ x y, J.Adj x y → deg J x = 2)
    (wide : ∀ x y, J.Adj x y → deg G x + deg G y ≤ k+1)
    (t : FromLists (G \ J) L) : FromLists G L := by
  classical
  obtain ⟨v,e,r,hv,he⟩ := t
  let H := G \ J
  let U := fun x => (nb H x).image (e x)
  let B := fun x => if S x then U x else insert (v x) (U x)
  let R := fun x y => L.edge x y \ (B x ∪ B y)
  have sym : ∀ x y, R x y = R y x := by
    intro x y
    unfold R
    rw [L.sym x y,Finset.union_comm]
  have size : ∀ x y, J.Adj x y → 2 ≤ (R x y).card := by
    intro x y a
    apply atLeast
    apply le_trans _ (L.es x y)
    have q := Finset.card_union_le (B x) (B y)
    have l : (U x).card ≤ deg H x := Finset.card_image_le
    have m : (U y).card ≤ deg H y := Finset.card_image_le
    have c : deg H x + 2 = deg G x := by rw [← cy x y a,degDiff sub]
    have g : deg H y + 2 = deg G y := by rw [← cy y x a.symm,degDiff sub]
    have := wide x y a
    have := Finset.card_insert_le (v x) (U x)
    have := Finset.card_insert_le (v y) (U y)
    rcases side a with ⟨i,j⟩|⟨i,j⟩ <;> simp only [B,i,j,↓reduceIte] at q ⊢ <;> omega
  have split : Split J (fun x => decide (S x)) := by
    intro x y a
    rcases side a with ⟨i,j⟩|⟨i,j⟩ <;> simp [i,j]
  have jd : ∀ x, deg J x ≤ 2 := by
    intro x
    by_cases w : 0 < deg J x
    · obtain ⟨y,a⟩ := Finset.card_pos.mp w
      exact (cy x y (memnb.mp a)).le
    omega
  obtain ⟨f,pr,hf⟩ := edgeTwoLists split jd sym size
  let g := fun x y => if J.Adj x y then f x y else e x y
  have out : ∀ {x y}, J.Adj x y → f x y ∉ B x := fun a h =>
    (Finset.mem_sdiff.mp (hf a)).2 (Finset.mem_union_left _ h)
  have ne : ∀ {x y z}, J.Adj x y → H.Adj x z → f x y ≠ e x z := by
    intro x y z a b w
    have s : f x y ∈ U x := Finset.mem_image.mpr ⟨z,memnb.mpr b,w.symm⟩
    exact out a (by unfold B; split; exact s; exact Finset.mem_insert_of_mem s)
  have ge : EdgeProper G g := by
    constructor
    · intro x y a
      by_cases b : J.Adj x y
      · simpa [g,b,b.symm] using pr.sym b
      · have c : ¬ J.Adj y x := fun t => b t.symm
        simpa [g,b,c] using r.sym (show H.Adj x y from ⟨a,b⟩)
    intro x y z a b w
    unfold g at w
    split at w <;> split at w
    · exact pr.inj (by assumption) (by assumption) w
    · exact (ne (by assumption) ⟨b,by assumption⟩ w).elim
    · exact (ne (by assumption) ⟨a,by assumption⟩ w.symm).elim
    · exact r.inj ⟨a,by assumption⟩ ⟨b,by assumption⟩ w
  apply restoreLow p d v g ge _ _ hv
  · intro x y a
    unfold g
    split
    · exact (Finset.mem_sdiff.mp (hf (by assumption))).1
    · exact he ⟨a,by assumption⟩
  · intro x y a i j
    exact r.vert ⟨a,fun z => by have := side z; tauto⟩
  · intro x y a i
    unfold g
    split
    · rename_i b
      exact fun z => out b (by simp [B,i,← z])
    · exact r.inc ⟨a,by assumption⟩

theorem noAlternator {S : V → Prop} (sub : J ≤ G) (p : Stable G S)
    (d : ∀ x, S x → 2 * deg G x < k)
    (side : ∀ ⦃x y⦄, J.Adj x y → (S x ∧ ¬ S y) ∨ (¬ S x ∧ S y))
    (wide : ∀ x y, J.Adj x y → deg G x + deg G y ≤ k+1)
    (hn : ¬ FromLists G L) (ih : ∀ H < G, FromLists H L) : J.IsAcyclic := by
  classical
  by_contra w
  obtain ⟨x,c,h⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp w
  let K := c.toSubgraph.spanningCoe
  have r : K ≤ J := c.toSubgraph.spanningCoe_le
  have cy : ∀ x y, K.Adj x y → deg K x = 2 := by
    intro u v a
    have t : (K.neighborSet u).ncard = 2 := h.isCycles_spanningCoe_toSubgraph ⟨v,a⟩
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,K.card_neighborSet_eq_degree] at t
    rwa [deg_eq]
  have q : K.Adj x c.snd := c.toSubgraph_adj_snd h.not_nil
  have s : K ≤ G := r.trans sub
  have lt : G \ K < G := lt_of_le_not_ge (fun _ _ a => a.1) (fun l => (l (s q)).2 q)
  exact hn (alternate s p d (fun _ _ a => side (r a)) cy (fun _ _ a => wide _ _ (r a)) (ih _ lt))

end TotalColoringConjecture
