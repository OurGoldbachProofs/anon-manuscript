import BostonMarkinMinimalRamificationLifting.BmrTameEquation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {I G : Type} [Group G]

def freeRows (G : Type) [Group G] (q : I → ℕ) (T : Set I) : Prop :=
  ∃ x y : I → G, Subgroup.closure (Set.range x) = ⊤ ∧ ∀ i ∈ T, tame (q i) (x i) (y i)

theorem row_test (q : I → ℕ) (T : Set I) :
    freeRows G q T ↔ ∃ x : I → G, Subgroup.closure (Set.range x) = ⊤ ∧
       ∀ i ∈ T, IsConj (x i) (x i ^ q i) := by
  simp only [isConj_iff]
  constructor
  · rintro ⟨x,y,hx,h⟩
    exact ⟨x,hx,fun i hi => ⟨y i,h i hi⟩⟩
  · rintro ⟨x,hx,h⟩
    classical
    refine ⟨x,fun i => if hi : i ∈ T then (h i hi).choose else 1,hx,?_⟩
    intro i hi
    simp only [hi,↓reduceDIte]
    exact (h i hi).choose_spec

theorem fewer_rows {q : I → ℕ} {U T : Set I} (h : U ⊆ T) (ht : freeRows G q T) :
    freeRows G q U := by
  obtain ⟨x,y,hx,hxy⟩ := ht
  exact ⟨x,y,hx,fun i hi => hxy i (h hi)⟩

theorem large_valuation (x : I → G) (hx : Subgroup.closure (Set.range x) = ⊤)
    (q : I → ℕ) (T : Set I) (h : ∀ i ∈ T, x i ^ q i = x i) :
    freeRows G q T :=
  ⟨x,fun _ => 1,hx,fun i hi => (centralizer_case (h i hi) _).mpr (Commute.one_left _)⟩

end BostonMarkinMinimalRamificationLifting

end
