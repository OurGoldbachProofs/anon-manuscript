import TotalColoringConjecture.TccMad
import TotalColoringConjecture.TccConformable
import TotalColoringConjecture.TccCycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

noncomputable def edgeCount (H : SimpleGraph V) : ℕ := by
  classical
  exact H.edgeFinset.card

theorem countTwice (H : SimpleGraph V) : ∑ x, deg H x = 2 * edgeCount H := by
  classical
  simp only [deg_eq,edgeCount,H.sum_degrees_eq_twice_card_edges]

noncomputable def credit8 (H : SimpleGraph V) :=
  ∑ x, ((if deg H x = 6 then 3 else 0) + spare H 4 x)

noncomputable def credit7 (H : SimpleGraph V) :=
  ∑ x, ((if deg H x = 4 ∨ deg H x = 5 then 2 else 0) +
    (if 5 ≤ deg H x then spare H 3 x else 0))

theorem eightSum (H : SimpleGraph V) :
    ∑ x, weight8 H x = 35 * orderOfSupport H + credit8 H := by
  simp only [weight8,orderOfSupport,credit8,Finset.sum_add_distrib,Finset.mul_sum,add_assoc]

theorem sevenSum (H : SimpleGraph V) :
    ∑ x, weight7 H x = 18 * orderOfSupport H + credit7 H := by
  simp only [weight7,orderOfSupport,credit7,Finset.sum_add_distrib,Finset.mul_sum,add_assoc]

def CoreMin (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ x, deg H x = 0 ∨ r ≤ deg H x

def EulerBound (H : SimpleGraph V) (faces : ℕ) : Prop :=
  2 + edgeCount H ≤ orderOfSupport H + faces

def FaceEight (G : SimpleGraph V) : Prop :=
  ∀ H ≤ G, (∃ x y, H.Adj x y) → CoreMin H 3 →
    ∃ f t : ℕ, EulerBound H f ∧ 4*f ≤ 2*edgeCount H + t ∧
      8*t < 3*orderOfSupport H + 64 + credit8 H

def FaceSeven (G : SimpleGraph V) : Prop :=
  ∀ H ≤ G, (∃ x y, H.Adj x y) → CoreMin H 2 →
    ∃ f t q : ℕ, EulerBound H f ∧ 5*f ≤ 2*edgeCount H + 2*t + q ∧
      10*(2*t+q) < 4*orderOfSupport H + 100 + 3*credit7 H

theorem faceEight (d : ∀ x, deg G x ≤ 6) (p : FaceEight G) : Choosable G 8 := by
  intro L
  by_contra hn
  obtain ⟨H,a,t,u⟩ := minimalFailure (fun J => FromLists J L) hn
  have c : Critical H L := ⟨fun x => (deg_mono a x).trans (d x),t,u⟩
  have e : ∃ x y, H.Adj x y := by
    by_contra! h
    exact t (emptyLists h (by decide) L)
  obtain ⟨f,j,h,b,q⟩ := p H a e fun x => ((c.structureLow (r := 3) rfl (by decide)).2 x).1
  unfold EulerBound at h
  have r := c.boundEight
  rw [eightSum,countTwice] at r
  omega

theorem faceSeven (d : ∀ x, deg G x ≤ 6) (p : FaceSeven G) : Choosable G 7 := by
  intro L
  by_contra hn
  obtain ⟨H,a,t,u⟩ := minimalFailure (fun J => FromLists J L) hn
  have c : Critical H L := ⟨fun x => (deg_mono a x).trans (d x),t,u⟩
  have e : ∃ x y, H.Adj x y := by
    by_contra! h
    exact t (emptyLists h (by decide) L)
  obtain ⟨f,j,z,h,b,q⟩ := p H a e fun x => ((c.structureLow (r := 2) rfl (by decide)).2 x).1
  unfold EulerBound at h
  have r := c.boundSeven
  rw [sevenSum,countTwice] at r
  omega

theorem squareConformable : Conformable (SimpleGraph.cycleGraph 4) := by
  let v := fun x : Fin 4 => x.val%2
  have d : (SimpleGraph.cycleGraph 4).maxDegree = 2 := by decide +kernel
  refine ⟨v,?_,?_,?_⟩
  · rw [d]; exact fun x => by unfold v; omega
  · exact (by decide +kernel : ∀ i j, (SimpleGraph.cycleGraph 4).Adj i j → v i ≠ v j)
  · rw [d]
    decide +kernel

theorem parityInsufficient : Conformable (SimpleGraph.cycleGraph 4) ∧
    Exact (SimpleGraph.cycleGraph 4) 4 := ⟨squareConformable,cycleExact (by decide)⟩

end TotalColoringConjecture
