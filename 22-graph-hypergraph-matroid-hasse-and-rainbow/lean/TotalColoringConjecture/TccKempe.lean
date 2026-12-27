import TotalColoringConjecture.TccRemove
import Mathlib.Combinatorics.SimpleGraph.Bipartite

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {V : Type*} {G : SimpleGraph V} {x y : V} {k : ℕ}

def Split (G : SimpleGraph V) (s : V → Bool) : Prop := ∀ ⦃u v⦄, G.Adj u v → s u ≠ s v

def EdgePaint (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ e, EdgeProper G e ∧ ∀ ⦃u v⦄, G.Adj u v → e u v < k

theorem splitOfBipartite (h : G.IsBipartite) : ∃ s, Split G s := by
  classical
  obtain ⟨U,W,p⟩ := h.exists_isBipartiteWith
  refine ⟨fun u => decide (u ∈ U),?_⟩
  intro u v q
  rcases p.mem_of_adj q with ⟨a,b⟩|⟨a,b⟩
  · have z : v ∉ U := fun c => Set.disjoint_left.mp p.disjoint c b
    simp [a,z]
  · have z := fun c => Set.disjoint_left.mp p.disjoint c a
    simp [b,show u ∉ U from z]

theorem kempe {s : V → Bool} (parts : Split G s) (xy : G.Adj x y)
    {e : V → V → ℕ} (h : EdgeProper (cut G x y) e)
    (bound : ∀ ⦃u v⦄, (cut G x y).Adj u v → e u v < k)
    {a b : ℕ} (ha : a < k) (hb : b < k)
    (hx : ∀ z, (cut G x y).Adj x z → a ≠ e x z)
    (hy : ∀ z, (cut G x y).Adj y z → b ≠ e y z) : EdgePaint G k := by
  classical
  let H := cut G x y
  let A := fun u => if s u = s x then a else b
  let R := fun u v => H.Adj u v ∧ e u v = A v
  let T := Relation.ReflTransGen R x
  have tx : T x := .refl
  have ty : ¬ T y := by
    intro q
    rcases q.cases_tail with w|⟨u,_,r,w⟩
    · exact xy.ne w.symm
    have c := (h.sym r).symm.trans w
    simp only [A,ite_eq_right (parts xy.symm)] at c
    exact hy u r.symm c.symm
  have closed : ∀ {u v}, T u → H.Adj u v → (e u v = a ∨ e u v = b) → T v := by
    intro u v t q w
    have d := parts q.1
    have j : e u v = A u ∨ e u v = A v := by
      unfold A
      cases m : s u <;> cases n : s v <;> cases s x <;> simp_all only [Bool.false_eq_true,
        Bool.true_eq_false,↓reduceIte] <;> tauto
    rcases j with r|r
    · rcases t.cases_tail with z|⟨z,tz,p,c⟩
      · subst u
        exact (hx v q (by simpa [A] using r.symm)).elim
      have zq := h.inj q p.symm (r.trans (c.symm.trans (h.sym p)))
      exact zq.symm ▸ tz
    · exact t.tail ⟨q,r⟩
  let f := fun u v => if T u then Equiv.swap a b (e u v) else e u v
  have notSwap : ∀ {u v}, H.Adj u v → T u → ¬T v → Equiv.swap a b (e u v) = e u v :=
    fun q t n => Equiv.swap_apply_of_ne_of_ne (fun r => n (closed t q (.inl r)))
      (fun r => n (closed t q (.inr r)))
  have pf : EdgeProper H f := by
    constructor
    · intro u v q
      unfold f
      split <;> split
      · rw [h.sym q]
      · exact (notSwap q (by assumption) (by assumption)).trans (h.sym q)
      · exact (h.sym q).trans (notSwap q.symm (by assumption) (by assumption)).symm
      · exact h.sym q
    intro u v z q r w
    apply h.inj q r
    unfold f at w
    split at w
    · exact (Equiv.swap a b).injective w
    · exact w
  have fx : ∀ z, H.Adj x z → b ≠ f x z := by
    intro z q w
    rw [show f x z = Equiv.swap a b (e x z) by simp [f,tx]] at w
    exact hx z q ((Equiv.swap a b).injective ((Equiv.swap_apply_left a b).trans w))
  have fy : ∀ z, H.Adj y z → b ≠ f y z := by simpa [f,ty] using hy
  refine ⟨_,insertEdge pf fx fy,?_⟩
  intro u v q
  by_cases r : Pair x y u v
  · rw [patched f b r]; exact hb
  rw [kept f b r]
  have w := bound (show H.Adj u v from ⟨q,r⟩)
  unfold f
  split
  · by_cases m : e u v = a
    · rw [m,Equiv.swap_apply_left]; exact hb
    by_cases n : e u v = b
    · rw [n,Equiv.swap_apply_right]; exact ha
    rwa [Equiv.swap_apply_of_ne_of_ne m n]
  · exact w

variable [Fintype V]

theorem konig {s : V → Bool} (parts : Split G s) (d : ∀ x, deg G x ≤ k) : EdgePaint G k := by
  by_contra fail
  obtain ⟨H,h,f,ih⟩ := minimalFailure (fun J => EdgePaint J k) fail
  by_cases r : ∃ x y, H.Adj x y
  · obtain ⟨x,y,xy⟩ := r
    obtain ⟨e,p,q⟩ := ih _ (cut_lt xy)
    have miss : ∀ u, deg (cut H x y) u < k →
        ∃ c < k, ∀ z, (cut H x y).Adj u z → c ≠ e u z := by
      intro u w
      obtain ⟨c,b,t⟩ := chooseOutside (Finset.range k) ((nb (cut H x y) u).image (e u))
        (by rw [Finset.card_range]; exact lt_of_le_of_lt Finset.card_image_le w)
      exact ⟨c,Finset.mem_range.mp b,fun z a w => t (Finset.mem_image.mpr ⟨z,memnb.mpr a,w.symm⟩)⟩
    have c := cut_degree xy
    have ax := (deg_mono h x).trans (d x)
    have ay := (deg_mono h y).trans (d y)
    obtain ⟨a,ha,wa⟩ := miss x (by omega)
    obtain ⟨b,hb,wb⟩ := miss y (by omega)
    exact f (kempe (s := s) (fun _ _ t => parts (h t)) xy p q ha hb wa wb)
  push Not at r
  exact f ⟨fun _ _ => 0,⟨fun _ => rfl,fun a => (r _ _ a).elim⟩,fun _ _ a => (r _ _ a).elim⟩

theorem bipartiteTotal (h : G.IsBipartite) (d : ∀ x, deg G x ≤ k) : Total G (k+2) := by
  obtain ⟨s,p⟩ := splitOfBipartite h
  obtain ⟨e,q,w⟩ := konig p d
  refine ⟨fun x => if s x then k else k+1,e,⟨q.sym,?_,?_,q.inj⟩,?_,fun r => by
    have := w r; omega⟩
  · intro x y r
    have := p r
    cases hx : s x <;> cases hy : s y <;> simp_all
  · intro x y r
    have := w r
    split <;> omega
  · intro x; split <;> omega

end TotalColoringConjecture
