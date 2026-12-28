import GracefulTreeLabelingAndDecompositions.GtlVariableBanana
import GracefulTreeLabelingAndDecompositions.GtlJoinAlpha
import GracefulTreeLabelingAndDecompositions.GtlStars

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

-- One center is identified with a zero-labeled outside leaf of the other star.
def doubleStar (p q : ℕ) :=
  wedge (SimpleGraph.starGraph (0 : Fin (p+2))) (SimpleGraph.starGraph (0 : Fin (q+1)))
    (Fin.last (p+1)) 0

theorem double_star_alpha (p q : ℕ) : Alpha (doubleStar p q) (p+1+q) :=
  amalgamate_alpha (fin_star (p+1)).complemented (fin_star q)
    (a := Fin.last (p+1)) (b := 0) (Nat.sub_self _) rfl

end GracefulTreeLabelingAndDecompositions

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {a b : V} {u : ℕ → V}
variable {L : ℕ → Finset V} {right : ℕ → Prop}

def mate (i : ℕ) := if i%2=0 then i+1 else i-1

theorem opposite_spoke {j : ℕ} (h : j<2*k+1) (r : 2*k+1 ≤ m) :
    zig m (j+1) + zig m (mate j+1) = m+1 := by
  unfold zig mate
  split_ifs <;> omega

structure PairedSides [Fintype V] (G : SimpleGraph V) (a b : V) (m k : ℕ)
    (u : ℕ → V) (L : ℕ → Finset V) (right : ℕ → Prop) : Prop where
  tree : G.IsTree
  order : Fintype.card V = m+1+1
  size : m = 2*k+1+mass L 0 (2*k+1)
  sorted : OrderedLoads L
  axis : G.Adj a b
  leftStem : ∀ i, i < 2*k+1 → ¬right i → G.Adj a (u i)
  rightStem : ∀ i, i < 2*k+1 → right i → G.Adj b (u i)
  pair : ∀ i, i < 2*k+1 → right i → mate i < 2*k+1 ∧ right (mate i)
  leaves : ∀ i, i < 2*k+1 → ∀ x ∈ L i, G.Adj (u i) x
  span : ∀ x, x=a ∨ x=b ∨ ∃ i, i < 2*k+1 ∧ (u i=x ∨ x ∈ L i)

variable [Fintype V]

theorem paired_five (h : PairedSides G a b m k u L right) :
    ∃ f, IsGraceful G (m+1) f ∧ f a = 0 ∧ f b = m+1 := by
  let S := Finset.Ico (k+1) (m-k)
  let z := fun x => if x = m+1 then b else spokeLabels (2*k+1) a u u (zag m x)
  let c := fun j => zig m (j+1)
  have sz := h.size
  have z0 : z 0=a := by simp [z,zag,spokeLabels]
  have z1 : z (m+1)=b := by simp [z]
  have eq : ∀ i, i<2*k+1 → z (c i)=u i := by
    intro i j
    have : c i ≤ m := zig_bound (by omega)
    dsimp only [z]
    rw [ite_eq_right (show c i ≠ m+1 by omega)]
    unfold c
    rw [zag_zig (by omega)]
    exact first_row _ _ _ j
  have bd : ∀ i, i<2*k+1 → Off S (m+1) (c i) := by
    intro i r
    simp only [Off,S,c,zig,Finset.mem_Ico]
    split <;> omega
  have p : Off S (m+1) 0 := ⟨by omega,by simp [S]⟩
  have q : Off S (m+1) (m+1) := ⟨le_rfl,by simp only [S,Finset.mem_Ico];omega⟩
  suffices ∃ f, IsGraceful G (m+1) f ∧ f (z 0)=0 ∧ ∀ x, Off S (m+1) x → f (z x)=x by
    obtain ⟨f,g,j,d⟩ := this
    exact ⟨f,g,by rwa [z0] at j,by rw [← z1];exact d _ q⟩
  apply label_crown h.tree h.order L h.sorted c (fun i => m+i%2) (by intro i; omega)
    (2*k+1) _ z S _ _ _ p.2
  · intro j l
    exact ⟨bd j l,by rw [eq j l];exact h.leaves j l⟩
  · intro x
    rcases h.span x with rfl|rfl|⟨i,j,t|t⟩
    · exact .inl ⟨0,p,z0⟩
    · exact .inl ⟨m+1,q,z1⟩
    · exact .inl ⟨_,bd i j,(eq i j).trans t⟩
    · exact .inr ⟨i,j,t⟩
  · intro d hd l
    by_cases t : d=m+1
    · exact .inr ⟨0,m+1,p,q,by rw [z0,z1];exact h.axis,by unfold gap;omega⟩
    by_cases y : d ≤ k ∨ m-k ≤ d
    · let i := zag m d - 1
      have j : i < 2*k+1 := by unfold i zag;split <;> omega
      have w : c i = d := by
        unfold c i
        rw [Nat.sub_add_cancel (show 1 ≤ zag m d by unfold zag; split <;> omega),
          zig_zag (by omega)]
      by_cases side : right i
      · obtain ⟨r,s⟩ := h.pair i j side
        have sum : c i + c (mate i) = m+1 := opposite_spoke j (by omega)
        exact .inr ⟨_,_,q,bd _ r,by rw [z1,eq _ r];exact h.rightStem _ r s,by unfold gap;omega⟩
      exact .inr ⟨_,_,p,bd _ j,by rw [z0,eq _ j];exact h.leftStem _ j side,by unfold gap;omega⟩
    exact .inl ⟨m-d,Finset.mem_Ico.mpr (by omega),by simp [gap,c,zig];omega⟩
  · intro j r
    simp only [c,zig]
    split_ifs <;> omega
  · dsimp [S];rw [Nat.card_Ico];omega
  · exact ⟨k+1,m-k,by omega,by omega,Or.inl rfl⟩
  · intro y r
    have := Finset.mem_Ico.mp r
    omega

-- Add one branch of arbitrary size and any number of direct leaves at one pole.
def extraBranch (p q : ℕ) :=
  wedge (SimpleGraph.starGraph (0 : Fin (q+1))) (SimpleGraph.starGraph (0 : Fin (p+2)))
    0 (Fin.last (p+1))

theorem extra_branch_zero (p q : ℕ) :
    ∃ t f, IsAlpha (extraBranch p q) (q+(p+1)) t f ∧ f (Sum.inl 0)=0 := by
  have g := (fin_star (p+1)).complemented
  have v : complement (p+1) Fin.val (Fin.last (p+1))=0 := Nat.sub_self _
  refine ⟨_,_,⟨join_at_cut (fin_star q) g.toIsGraceful (a := 0) rfl v,
    Nat.add_le_add (fin_star q).cut g.cut,join_cross (fin_star q) g (a := 0) rfl v⟩,rfl⟩

theorem paired_extension_five [DecidableEq V] (h : PairedSides G a b m k u L right)
    (x : V) (s : x=a ∨ x=b) (p q : ℕ) :
    Graceful (wedge (extraBranch p q) G (Sum.inl 0) x) (q+(p+1)+(m+1)) := by
  obtain ⟨_,_,j,y⟩ := extra_branch_zero p q
  obtain ⟨_,g,r,t⟩ := paired_five h
  rcases s with rfl|rfl
  · exact amalgamate_zero j g y r
  · exact amalgamate_zero j g.complemented y (by simp [complement,t])

theorem paired_leaves_five [DecidableEq V] (h : PairedSides G a b m k u L right)
    (x : V) (s : x=a ∨ x=b) (q : ℕ) :
    Graceful (wedge (SimpleGraph.starGraph (0 : Fin (q+1))) G 0 x) (q+(m+1)) := by
  obtain ⟨_,g,r,t⟩ := paired_five h
  rcases s with rfl|rfl
  · exact amalgamate_zero (fin_star q) g rfl r
  · exact amalgamate_zero (fin_star q) g.complemented rfl (by simp [complement,t])

end GracefulTreeLabelingAndDecompositions
