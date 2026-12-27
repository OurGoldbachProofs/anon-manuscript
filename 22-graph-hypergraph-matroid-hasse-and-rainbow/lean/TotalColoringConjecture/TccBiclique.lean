import TotalColoringConjecture.TccComplete
import TotalColoringConjecture.TccRemove

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {m n : ℕ}

abbrev biclique (m n : ℕ) := completeBipartiteGraph (Fin m) (Fin n)

theorem leftDegree (x : Fin m) : deg (biclique m n) (.inl x) = n := by
  classical
  have h : nb (biclique m n) (.inl x) =
      (Finset.univ : Finset (Fin n)).image Sum.inr := by
    ext z
    cases z <;> simp [memnb,biclique,completeBipartiteGraph_adj]
  rw [deg,h,Finset.card_image_of_injective _ Sum.inr_injective,Finset.card_univ,Fintype.card_fin]

theorem rightDegree (x : Fin n) : deg (biclique m n) (.inr x) = m := by
  classical
  have h : nb (biclique m n) (.inr x) =
      (Finset.univ : Finset (Fin m)).image Sum.inl := by
    ext z
    cases z <;> simp [memnb,biclique,completeBipartiteGraph_adj]
  rw [deg,h,Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_univ,Fintype.card_fin]

theorem bicliqueDegree [DecidableRel (biclique m n).Adj] (a : 0 < m) (b : 0 < n) :
    (biclique m n).maxDegree = max m n := by
  apply le_antisymm
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    rintro (x|x) <;> rw [← deg_eq]
    · rw [leftDegree]; exact le_max_right _ _
    · rw [rightDegree]; exact le_max_left _ _
  apply max_le
  · have q := (biclique m n).degree_le_maxDegree (.inr ⟨0,b⟩)
    rwa [← deg_eq,rightDegree] at q
  · have q := (biclique m n).degree_le_maxDegree (.inl ⟨0,a⟩)
    rwa [← deg_eq,leftDegree] at q

def idx : Fin m ⊕ Fin n → ℕ := Sum.elim Fin.val Fin.val

theorem bicliqueUpper (h : m ≤ n) (p : 0 < n) :
    Total (biclique m n) (if m = n then n+2 else n+1) := by
  let v : Fin m ⊕ Fin n → ℕ := Sum.elim (fun _ => n) (fun y =>
    if m = n then n+1 else (y.val + m)%n)
  let e := fun x y : Fin m ⊕ Fin n => (idx x + idx y)%n
  have a : ∀ y : Fin n, (y.val+m)%n < n := fun _ => Nat.mod_lt _ p
  have r : ∀ x : Fin m ⊕ Fin n, idx x < n := by
    rintro (x|x)
    · exact x.isLt.trans_le h
    · exact x.isLt
  refine ⟨v,e,⟨fun {x y} _ => by simp [e,add_comm],?_,?_,?_⟩,?_,?_⟩
  · rintro (x|x) (y|y) q <;> simp [biclique,completeBipartiteGraph_adj] at q
    · simp [v]; split <;> first | omega | exact (a y).ne'
    · simp [v]; split <;> first | omega | exact (a x).ne
  · rintro (x|x) (y|y) q <;> simp [biclique,completeBipartiteGraph_adj] at q
    · exact (Nat.mod_lt _ p).ne'
    change (if m = n then _ else (x.val + m)%n) ≠ (x.val + y.val)%n
    split
    · have := Nat.mod_lt (x.val + y.val) p
      omega
    · intro w
      have := residueCancel w (by omega) (y.isLt.trans_le h)
      omega
  · intro x y z q t w
    have u := residueCancel w (r y) (r z)
    cases x <;> cases y <;> cases z <;>
      simp [biclique,completeBipartiteGraph_adj,idx,Fin.ext_iff] at q t u ⊢ <;> assumption
  · rintro (x|x) <;> simp [v] <;> split <;> try omega
    have := a x
    omega
  intro x y _
  have := Nat.mod_lt (idx x + idx y) p
  unfold e
  split <;> omega

theorem balancedBarrier (p : 0 < n) : ¬ Total (biclique n n) (n+1) := by
  classical
  rintro ⟨v,e,t⟩
  let i : Fin n := ⟨0,p⟩
  have s : ∀ j : Fin n, ∃ x : Fin n, e (.inr j) (.inl x) = v (.inl i) := by
    intro j
    have h : (biclique n n).Adj (.inr j) (.inl i) := by
      simp [biclique,completeBipartiteGraph_adj]
    obtain ⟨x,hx,r⟩ := t.full (x := .inr j) (by rw [← deg_eq,rightDegree])
      (t.vb _) (t.vert h)
    cases x with
    | inl x => exact ⟨x,r⟩
    | inr x => simp [biclique,completeBipartiteGraph_adj] at hx
  choose f hf using s
  have adj : ∀ j k : Fin n, (biclique n n).Adj (.inl j) (.inr k) := by
    simp [biclique,completeBipartiteGraph_adj]
  have g : ∀ j, e (.inl (f j)) (.inr j) = v (.inl i) :=
    fun j => (t.sym (adj _ _)).trans (hf j)
  have q : Function.Injective f := by
    intro j k w
    have u := g j
    rw [w] at u
    exact Sum.inr.inj (t.inj (adj _ _) (adj _ _) (u.trans (g k).symm))
  obtain ⟨j,r⟩ := Finite.surjective_of_injective q i
  have u := g j
  rw [r] at u
  exact t.inc (adj _ _) u.symm

theorem balanced (p : 0 < n) : Exact (biclique n n) (n+2) := by
  refine ⟨by simpa using bicliqueUpper (le_refl n) p,fun k t => ?_⟩
  have : ¬ k ≤ n+1 := fun h => balancedBarrier p (t.mono h)
  omega

theorem unbalanced (a : 0 < m) (b : 0 < n) (q : m ≠ n) :
    Exact (biclique m n) (max m n + 1) := by
  classical
  let : NeZero m := ⟨a.ne'⟩
  refine ⟨?_,fun _ t => by rw [← bicliqueDegree a b]; exact t.lower⟩
  rcases le_total m n with h|h
  · simpa [q,max_eq_right h] using bicliqueUpper h b
  rw [max_eq_left h]
  have t : Total (biclique n m) (m+1) := by simpa [Ne.symm q] using bicliqueUpper h a
  apply t.pull Sum.swap (Equiv.sumComm _ _).injective
  rintro (x|x) (y|y) <;> simp [biclique,completeBipartiteGraph_adj]

end TotalColoringConjecture
