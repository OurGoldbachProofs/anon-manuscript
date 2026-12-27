import KugaSatakeCliffordLifting.KscSpread

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

abbrev CostBase := CofiniteTopology (Option ℕ)

def pointAt (d : ℕ) : CostBase := CofiniteTopology.of (some d)

def special : CostBase := CofiniteTopology.of none

abbrev CostClass (b : CostBase) := {d : ℕ // pointAt d = b}

def costAtlas : CycleAtlas CostBase (fun _ => Unit) CostClass (fun _ => ℚ)
    (fun _ _ => 1) (fun _ => 1) where
  base d _ := pointAt d
  cycle d _ := ⟨d,rfl⟩
  properImage d s _ := CofiniteTopology.isClosed_iff.mpr
    (.inr (s.toFinite.image _))
  specialize _ := by simp

def costPoints : Reductions ℕ CostBase (fun _ => Unit) CostClass (fun _ => ℚ)
    (fun _ _ => 1) (fun _ => 1) costAtlas where
  point := pointAt
  cost := id
  parameter _ := ()
  liesOver _ := rfl
  classEq _ := rfl

theorem cofiniteDense : DenseRange pointAt := by
  have hi : Function.Injective pointAt := fun _ _ e =>
    Option.some.inj (CofiniteTopology.of.injective e)
  have h : closure (Set.range pointAt) = Set.univ :=
    (CofiniteTopology.isClosed_iff.mp isClosed_closure).resolve_right
      (fun he => Set.infinite_range_of_injective hi (he.subset subset_closure))
  intro x
  rw [h]
  exact Set.mem_univ _

theorem costCounterexample :
    DenseRange costPoints.point ∧
    (∀ d, Nonempty (CostClass (costPoints.point d))) ∧
    (∀ D, ∃ p, D < costPoints.cost p) ∧ IsEmpty (CostClass special) := by
  have he : IsEmpty (CostClass special) := ⟨fun x => by
    have h : some x.val = none := CofiniteTopology.of.injective x.property
    contradiction⟩
  refine ⟨cofiniteDense,fun d => ⟨⟨d,rfl⟩⟩,?_,he⟩
  exact noUniformBound costAtlas costPoints cofiniteDense special (fun z => isEmptyElim z)

theorem uniqueCost (d D : ℕ) : pointAt d ∈ bounded costAtlas D ↔ d ≤ D := by
  constructor
  · intro h
    obtain ⟨i,_,_,e⟩ := Set.mem_iUnion.mp h
    have eq : i.val = d := Option.some.inj (CofiniteTopology.of.injective e)
    exact eq ▸ Nat.le_of_lt_succ i.isLt
  · exact fun h => Set.mem_iUnion.mpr ⟨⟨d,Nat.lt_succ_of_le h⟩,(),rfl,rfl⟩

end KugaSatakeCliffordLifting
