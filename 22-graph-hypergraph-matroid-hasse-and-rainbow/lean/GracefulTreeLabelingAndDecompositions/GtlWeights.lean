import GracefulTreeLabelingAndDecompositions.GtlLabels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

def weight (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun a b => gap (f a) (f b),fun _ _ => gap_comm _ _⟩

theorem weight_pair (g : V → ℕ) (x y : V) : weight g s(x,y) = gap (g x) (g y) := rfl

theorem distinct_iff : Distinct G f ↔ Set.InjOn (weight f) G.edgeSet := by
  constructor
  · intro h a ha b hb e
    induction a using Sym2.ind with
    | _ x y =>
      induction b using Sym2.ind with
      | _ u v => exact Sym2.eq_iff.mpr (h ha hb e)
  · intro h x y u v p q e
    exact Sym2.eq_iff.mp (h (x₁ := s(x,y)) (x₂ := s(u,v)) p q e)

variable [Fintype G.edgeSet]

def spectrum (G : SimpleGraph V) [Fintype G.edgeSet] (g : V → ℕ) : Finset ℕ :=
  G.edgeFinset.image (weight g)

theorem mem_spectrum {d : ℕ} : d ∈ spectrum G f ↔ ∃ x y, G.Adj x y ∧ gap (f x) (f y) = d := by
  rw [spectrum, Finset.mem_image]
  constructor
  · rintro ⟨a,ha,e⟩
    induction a using Sym2.ind with
    | _ x y => exact ⟨x,y,SimpleGraph.mem_edgeFinset.mp ha,e⟩
  · rintro ⟨x,y,p,e⟩
    exact ⟨s(x,y),SimpleGraph.mem_edgeFinset.mpr p,e⟩

theorem spectrum_subset (b : ∀ x, f x ≤ m) (i : Function.Injective f) :
    spectrum G f ⊆ Finset.Icc 1 m := by
  intro d h
  obtain ⟨x,y,e,rfl⟩ := mem_spectrum.mp h
  exact Finset.mem_Icc.mpr ⟨gap_pos.mpr (i.ne e.ne),gap_bound (b x) (b y)⟩

theorem spectrum_card : (spectrum G f).card = G.edgeFinset.card ↔ Distinct G f := by
  rw [spectrum,Finset.card_image_iff,distinct_iff,SimpleGraph.coe_edgeFinset]

end GracefulTreeLabelingAndDecompositions
