import GracefulTreeLabelingAndDecompositions.GtlTransferFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

variable {H : SimpleGraph V} {a b : V} {S : V → Prop}

theorem shift_cover (g : IsGraceful G m f) (s : Shift G H a b S) (p : Balanced f a b S) :
    Covers H m f := by
  intro d l r
  obtain ⟨x,y,u,e⟩ := g.covers d l r
  by_cases c : stubs a S s(x,y)
  · obtain ⟨z,t,w⟩ := c
    obtain ⟨j,q,n⟩ := p z t
    refine ⟨b,j,shift_adj s q,?_⟩
    change weight f s(b,j) = d
    rw [← shift_weight n,← w]
    exact e
  · exact ⟨x,y,(s.edges s(x,y)).mpr (.inl ⟨u,c⟩),e⟩

theorem shift_unique (g : IsGraceful G m f) (s : Shift G H a b S) (p : Balanced f a b S) :
    Distinct H f := by
  have i := distinct_iff.mp g.unique
  rw [distinct_iff]
  intro x hx y hy eq
  rcases (s.edges x).mp hx with ⟨t,u⟩|⟨v,hv,rfl⟩ <;>
    rcases (s.edges y).mp hy with ⟨l,r⟩|⟨w,hw,rfl⟩
  · exact i t l eq
  · obtain ⟨z,q,n⟩ := p w hw
    rw [Nat.add_comm] at n
    rw [← shift_weight n] at eq
    exact (u ⟨z,q,i t (s.old z q : s(a,z) ∈ G.edgeSet) eq⟩).elim
  · obtain ⟨z,q,n⟩ := p v hv
    rw [Nat.add_comm] at n
    rw [← shift_weight n] at eq
    exact (r ⟨z,q,i l (s.old z q : s(a,z) ∈ G.edgeSet) eq.symm⟩).elim
  · obtain ⟨z,q,n⟩ := p v hv
    obtain ⟨j,o,k'⟩ := p w hw
    rw [Nat.add_comm] at n k'
    rw [← shift_weight n,← shift_weight k'] at eq
    have d := i (s.old z q : s(a,z) ∈ G.edgeSet) (s.old j o : s(a,j) ∈ G.edgeSet) eq
    have e : z = j := by rcases Sym2.eq_iff.mp d with u|u <;> exact u.2.trans (by grind)
    subst j
    have := g.inj (show f v = f w by omega)
    rw [this]

theorem transfer (g : IsGraceful G m f) (s : Shift G H a b S) (p : Balanced f a b S) :
    IsGraceful H m f := ⟨g.bound,g.inj,shift_cover g s p,shift_unique g s p⟩

end GracefulTreeLabelingAndDecompositions
