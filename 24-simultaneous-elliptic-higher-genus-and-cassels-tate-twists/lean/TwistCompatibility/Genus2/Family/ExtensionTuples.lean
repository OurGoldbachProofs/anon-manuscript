import TwistCompatibility.Genus2.Family.ExtensionSound

namespace TwistCompatibility.Genus2.Curves.Extension

/-- Tuples are distinct even when two local equations coincide. -/
def tuples : Choices → List (List ℕ)
  | [] => [[]]
  | b :: c => (List.finRange b.length).flatMap fun i =>
      (tuples c).map (i.val :: ·)

theorem no_duplicates (c : Choices) : (tuples c).Nodup := by
  induction c with
  | nil => simp [tuples]
  | cons b c ih =>
    rw [tuples,List.nodup_flatMap]
    constructor
    · intro i _
      exact ih.map (fun _ _ h => (List.cons.inj h).2)
    · apply List.Pairwise.imp _ (List.nodup_finRange _)
      intro i j h
      apply List.disjoint_iff_ne.mpr
      intro x hx y hy he
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact h (Fin.ext (List.cons.inj he).1)

theorem exhaustive (c : Choices) (z : List ℕ) :
    z ∈ tuples c ↔ List.Forall₂ (· < ·) z (c.map List.length) := by
  induction c generalizing z with
  | nil => cases z <;> simp [tuples]
  | cons b c ih =>
    cases z with
    | nil => simp [tuples]
    | cons j z =>
      simp only [tuples,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,
        List.cons.injEq,List.map_cons,List.forall₂_cons,←ih]
      constructor
      · rintro ⟨i,x,hx,hj,rfl⟩
        exact ⟨hj ▸ i.isLt,hx⟩
      · rintro ⟨hj,hz⟩
        exact ⟨⟨j,hj⟩,z,hz,rfl,rfl⟩

theorem select_cons (b : Block) (c : Choices) (i : Fin b.length) (z : List ℕ) :
    select (b :: c) (i.val :: z) = b.get i ++ select c z := by
  simp [select]

theorem all_systems (c : Choices) : systems c = (tuples c).map (select c) := by
  induction c with
  | nil => rfl
  | cons b c ih =>
    rw [systems,tuples,List.map_flatMap,ih]
    conv => lhs; arg 2; rw [←List.map_get_finRange b]
    rw [List.flatMap_map]
    apply congrArg (fun f => (List.finRange b.length).flatMap f)
    funext i
    simp only [Function.comp_def,List.map_map, select_cons]

theorem arities :
    gFamily.map List.length = [2,4,2,2,4] ∧
    fFamily.map List.length = [2,4,2,4,4] ∧
    tripleFamily.map List.length = [2,4,2,4,4,4] ∧
    hFamily.map List.length = [2,4,4,4,4] ∧ dFamily.map List.length = [2,4,4,4,4] := by
  decide +kernel

def ends : Choices → Choices
  | r :: t :: c => r :: t :: c.map (·.take 2)
  | c => c

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem binary_checks :
    check 20 (ends gFamily) = true ∧
    check 20 (ends fFamily) = true ∧
    check 24 (ends tripleFamily) = true ∧
    tally 20 (ends gFamily) = 0 ∧ tally 20 (ends fFamily) = 0 ∧
    tally 24 (ends tripleFamily) = 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

end TwistCompatibility.Genus2.Curves.Extension
