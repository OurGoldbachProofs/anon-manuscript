import TotalColoringConjecture.TccSubcubic
import TotalColoringConjecture.TccComplete
import Mathlib.Combinatorics.SimpleGraph.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k l : ℕ}

theorem cartesian (a : Total G k) (b : EdgePaint H l)
    (p : W → ℕ) (hp : ∀ x, p x < k) (q : ∀ ⦃x y⦄, H.Adj x y → p x ≠ p y) :
    Total (G □ H) (k+l) := by
  classical
  obtain ⟨v,e,r⟩ := a
  obtain ⟨f,s,t⟩ := b
  let c := fun x : V × W => (p x.2 + v x.1)%k
  let g := fun x y : V × W => if x.2 = y.2 then (p x.2 + e x.1 y.1)%k else k + f x.2 y.2
  have ck : ∀ x, c x < k := fun x => Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt (hp x.2))
  have ek : ∀ x y : V × W, (p x.2 + e x.1 y.1)%k < k :=
    fun x _ => Nat.mod_lt _ ((Nat.zero_le _).trans_lt (hp x.2))
  refine ⟨c,g,⟨?_,?_,?_,?_⟩,fun x => (ck x).trans_le (by omega),?_⟩
  · intro x y h
    rcases h with ⟨u,w⟩|⟨u,_⟩
    · simp [g,w,r.sym u]
    · simp [g,u.ne,u.ne.symm,s.sym u]
  · intro x y h z
    unfold c at z
    rcases h with ⟨u,w⟩|⟨u,w⟩
    · rw [w] at z
      exact r.vert u (residueCancel z (r.vb _) (r.vb _))
    rw [w,add_comm (p _),add_comm (p y.2)] at z
    exact q u (residueCancel z (hp _) (hp _))
  · intro x y h
    rcases h with ⟨u,w⟩|⟨u,_⟩
    · unfold g c
      rw [ite_eq_left w]
      exact fun z => r.inc u (residueCancel z (r.vb _) (r.eb u))
    unfold g
    rw [ite_eq_right u.ne]
    exact (lt_of_lt_of_le (ck x) (Nat.le_add_right _ _)).ne
  · intro x y z h m w
    unfold g at w
    rcases h with ⟨u,a⟩|⟨u,a⟩ <;> rcases m with ⟨o,b⟩|⟨o,b⟩
    · rw [ite_eq_left a,ite_eq_left b] at w
      exact Prod.ext (r.inj u o (residueCancel w (r.eb u) (r.eb o))) (a.symm.trans b)
    · rw [ite_eq_left a,ite_eq_right o.ne] at w
      have := ek x y; omega
    · rw [ite_eq_right u.ne,ite_eq_left b] at w
      have := ek x z; omega
    rw [ite_eq_right u.ne,ite_eq_right o.ne] at w
    exact Prod.ext (a.symm.trans b) (s.inj u o (Nat.add_left_cancel w))
  intro x y h
  unfold g
  rcases h with ⟨_,w⟩|⟨u,_⟩
  · rw [ite_eq_left w]; exact (ek x y).trans_le (by omega)
  rw [ite_eq_right u.ne]
  exact Nat.add_lt_add_left (t u) _

theorem productOfTotals (a : Total G k) (b : Total H l) (p : l ≤ k) :
    Total (G □ H) (k+l) := by
  obtain ⟨v,e,t⟩ := b
  exact cartesian a ⟨e,⟨t.sym,t.inj⟩,fun _ _ h => t.eb h⟩ v
    (fun x => (t.vb x).trans_le p) (fun _ _ h => t.vert h)

variable [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem productDegree [Nonempty V] [Nonempty W] [DecidableRel (G □ H).Adj] :
    (G □ H).maxDegree = G.maxDegree + H.maxDegree := by
  apply le_antisymm
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro x
    rw [SimpleGraph.degree_boxProd]
    exact Nat.add_le_add (G.degree_le_maxDegree _) (H.degree_le_maxDegree _)
  obtain ⟨x,a⟩ := G.exists_maximal_degree_vertex
  obtain ⟨y,b⟩ := H.exists_maximal_degree_vertex
  have q := (G □ H).degree_le_maxDegree (x,y)
  rw [SimpleGraph.degree_boxProd] at q
  rw [a,b]
  exact q

omit [Fintype V] [DecidableRel G.Adj] in
theorem bipartiteFactor (a : Total G k) (b : H.IsBipartite) (p : 2 ≤ k) :
    Total (G □ H) (k+H.maxDegree) := by
  obtain ⟨s,q⟩ := splitOfBipartite b
  apply cartesian a (konig q (fun x => by rw [deg_eq]; exact H.degree_le_maxDegree x))
    (fun x => (s x).toNat)
  · intro x
    cases s x <;> simp <;> omega
  intro x y t w
  exact q t (by cases u : s x <;> cases v : s y <;> simp_all)

theorem productSharp [Nonempty V] [Nonempty W] (a : Total G (G.maxDegree+1))
    (b : H.IsBipartite) (p : 1 ≤ G.maxDegree) :
    Exact (G □ H) (G.maxDegree + H.maxDegree + 1) := by
  classical
  refine ⟨?_,fun _ t => by rw [← productDegree]; exact t.lower⟩
  simpa [Nat.add_right_comm G.maxDegree 1] using bipartiteFactor a b (by omega)

theorem productUpper (a : Total G (G.maxDegree+2)) (b : H.IsBipartite) :
    Total (G □ H) (G.maxDegree + H.maxDegree + 2) := by
  simpa [Nat.add_right_comm G.maxDegree 2] using bipartiteFactor a b (by omega)

theorem smallDegree (d : G.maxDegree ≤ 3) : Total G (G.maxDegree+2) := by
  by_cases r : G.maxDegree = 3
  · rw [r]; exact rosenfeldVijayaditya d
  obtain ⟨S,p,t⟩ := stableDominating G
  have bound : ∀ x, deg G x ≤ G.maxDegree := fun x => by rw [deg_eq]; exact G.degree_le_maxDegree x
  have u : ∀ x, deg (outside G S) x ≤ 1 := by
    intro x
    have h := (splitDeg G S x).trans (bound x)
    by_cases w : S x
    · have z : nb (outside G S) x = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun _ q => (memnb.mp q).2.1 w
      simp [deg,z]
    obtain ⟨y,a,b⟩ := t x w
    have := degPos (show (crossing G S).Adj x y from ⟨a,.inr ⟨w,b⟩⟩)
    omega
  exact stableRemainder p bound (fun x => (u x).trans (by decide))
    (fun x _ _ z _ => by have := u x; omega)

end TotalColoringConjecture
