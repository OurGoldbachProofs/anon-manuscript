import CondensedZenith.CoherentDigits

/-! The finite exceptional sets may be counted as cells or coordinates. -/

noncomputable section
open scoped Classical
namespace CondensedZenith.Coherence
variable {J : Type}

def column (x : Cell J) : J × ℕ := (x.1.1,x.2)

theorem finite_iff {u v : Labels J} (hu : admissible u) (hv : admissible v)
    (S : Set (Cell J)) :
    (difference S u v).Finite ↔ (column '' difference S u v).Finite := by
  refine ⟨fun h => h.image _,fun h => ?_⟩
  let marks (y : J × ℕ) := {r : ℕ | u ((y.1,r),y.2) ≠ 0} ∪
    {r : ℕ | v ((y.1,r),y.2) ≠ 0}
  let cells (y : J × ℕ) := (fun r => ((y.1,r),y.2)) '' marks y
  have hm (y : J × ℕ) : (cells y).Finite :=
    ((hu _ _).union (hv _ _)).image _
  refine (h.biUnion (fun y _ => hm y)).subset ?_
  rintro ⟨⟨j,r⟩,i⟩ hx
  refine Set.mem_iUnion.mpr ⟨(j,i),Set.mem_iUnion.mpr ⟨⟨_,hx,rfl⟩,r,?_,rfl⟩⟩
  by_cases e : u ((j,r),i) = 0
  · exact Or.inr (fun f => hx.2 (e.trans f.symm))
  exact Or.inl e

def agreement (S : Set (Cell J)) (u v : Labels J) : Prop :=
  (column '' difference S u v).Finite

def compatibleColumns (z : Weight J → Labels J) (m : ℕ) : Prop :=
  ∀ a b, finer b a → agreement (region (weaker a m)) (z b) (z a)

theorem glue (hp : principle J) (z : Weight J → Labels J)
    (hv : ∀ a, admissible (z a)) (hz : compatibleColumns z 0)
    (normalize : Cell J → ℤ → ℤ)
    (hn : ∀ a x, normalize x (z a x) = z a x) (hi : ∀ x y, normalize x (normalize x y) = normalize x y) :
    ∃ t : Labels J, admissible t ∧ (∀ x, normalize x (t x) = t x) ∧
      ∀ m, compatibleColumns z m → ∀ a, agreement (region (weaker a m)) t (z a) := by
  have trans (m : ℕ) (h : compatibleColumns z m) : compatible z m :=
    fun a b hab => (finite_iff (hv b) (hv a) _).mpr (h a b hab)
  obtain ⟨t,ht,he,hw⟩ := simultaneous hp z hv (trans 0 hz) normalize hn hi
  exact ⟨t,ht,he,fun m hm a => (hw _ (trans _ hm) a).image _⟩

end CondensedZenith.Coherence
