import VizingCartesianDominationSystems.VcdLayers
import VizingCartesianDominationSystems.VcdAssign

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}
variable {P Q : Finset W} {f : W → W}

noncomputable def outside (T P : Finset W) := select T fun y => y ∉ P

noncomputable def remain (U Q : Finset W) (G : SimpleGraph V) (D : Finset (V × W))
    (f : W → W) (x : V) :=
  select Q fun z => x ∉ missed G (project D (cell U f z))

omit [Fintype W] in
theorem remain_card (U Q : Finset W) (G : SimpleGraph V) (D : Finset (V × W))
    (f : W → W) (x : V) :
    missingCount U Q G D f x + (remain U Q G D f x).card = Q.card :=
  split_card _ _

theorem replace_cover (hd : Dominates (G.boxProd H) D)
    (ha : Assignment H (missed H P) Q f) (x : V) {y : W} (hy : y ∈ missed H P) :
    Hits H (outside (row D x) P) y ∨ Hits H (remain (missed H P) Q G D f x) y := by
  by_cases hm : x ∈ missed G (project D (cell (missed H P) f (f y)))
  · obtain ⟨v,hv,he⟩ := vertical hd hm y (selected.mpr ⟨hy,rfl⟩)
    exact Or.inl ⟨v,selected.mpr ⟨hv,fun h => (in_missed H).mp hy ⟨v,h,he⟩⟩,he⟩
  · exact Or.inr ⟨f y,selected.mpr ⟨(ha y hy).1, hm⟩,(ha y hy).2⟩

theorem replace_local (hd : Dominates (G.boxProd H) D)
    (ha : Assignment H (missed H P) Q f) (hq : Q.card = cost H (missed H P)) (x : V) :
    missingCount (missed H P) Q G D f x ≤ (outside (row D x) P).card := by
  classical
  let T := outside (row D x) P
  let B := remain (missed H P) Q G D f x
  have hc : Covers H (missed H P) (T ∪ B) := fun _ hy =>
    (replace_cover hd ha x hy).elim (enlarge H Finset.subset_union_left)
      (enlarge H Finset.subset_union_right)
  have hh := (cost_le H hc).trans (Finset.card_union_le T B)
  have ht := remain_card (missed H P) Q G D f x
  unfold T B at hh
  omega

end VizingCartesianDominationSystems
