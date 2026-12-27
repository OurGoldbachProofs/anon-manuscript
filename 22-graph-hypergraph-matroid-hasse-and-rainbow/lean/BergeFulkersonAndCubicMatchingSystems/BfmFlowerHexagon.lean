import BergeFulkersonAndCubicMatchingSystems.BfmFlowerTurns
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

/-! The six legal spoke arrangements form a hexagon. Consecutive
arrangements have the same signed entry on a shared spoke. -/

def arc : Fin 6 → Star Dir :=
  ![(.z, .f, .r), (.r, .f, .z), (.r, .z, .f),
    (.z, .r, .f), (.f, .r, .z), (.f, .z, .r)]

theorem hasArc (s : Star Dir) : Legal s → ∃ i, arc i = s := by
  rcases s with ⟨a, b, c⟩
  unfold Legal One
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem enumerateArcs (h : Fin 6 → Star Dir) (hl : ∀ i, Legal (h i))
    (hi : Function.Injective h) :
    ∃ r : Fin 6 → Fin 6, Function.Surjective r ∧ ∀ i, h (r i) = arc i := by
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice (fun i => hasArc (h i) (hl i))
  have hfi : Function.Injective f := fun i j he => hi (by rw [← hf i, he, hf j])
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice (Finite.surjective_of_injective hfi)
  have hri : Function.Injective r := fun i j he => by rw [← hr i, he, hr j]
  exact ⟨r, Finite.surjective_of_injective hri, fun i => by rw [← hf, hr]⟩

theorem neighbour : ∀ i j : Fin 6, i.val + 1 = j.val →
    ∃ t, cell (arc i) t = cell (arc j) t ∧ Triple (owner (arc i)) (owner (arc j)) t := by
  unfold Triple
  decide +kernel

theorem alongArcs (h : Fin 6 → Star Dir) (hl : ∀ i, Legal (h i))
    (hi : Function.Injective h) (b : Fin 6 → Bool)
    (hf : ∀ i j t, cell (h i) t = cell (h j) t →
        Triple (owner (h i)) (owner (h j)) t → b i = b j) :
    ∃ s, ∀ i, b i = s := by
  obtain ⟨r, hr, he⟩ := enumerateArcs h hl hi
  have step (i j : Fin 6) (a : i.val+1 = j.val) : b (r i) = b (r j) := by
    obtain ⟨t, ht, hd⟩ := neighbour i j a
    apply hf _ _ t
    · rw [he, he, ht]
    · rw [he, he]
      exact hd
  have run (i : Fin 6) : b (r i) = b (r 0) := by
    have h₁ := step 0 1 rfl
    have h₂ := step 1 2 rfl
    have h₃ := step 2 3 rfl
    have h₄ := step 3 4 rfl
    have h₅ := step 4 5 rfl
    fin_cases i
    · rfl
    · exact h₁.symm
    · exact (h₁.trans h₂).symm
    · exact ((h₁.trans h₂).trans h₃).symm
    · exact (((h₁.trans h₂).trans h₃).trans h₄).symm
    · exact ((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).symm
  refine ⟨b (r 0), fun i => ?_⟩
  obtain ⟨j, rfl⟩ := hr i
  exact run j

theorem rotation (h p q : Fin 6 → Star Dir)
    (hl : ∀ i, Legal (h i)) (hi : Function.Injective h)
    (hp : ∀ i, misses (p i) = 1) (hq : ∀ i, misses (q i) = 1)
    (hs : ∀ i t, Legal (side (cell (h i) t) (cell (p i) t) (cell (q i) t)))
    (hj : ∀ t, Function.Injective
      (fun i => side (cell (h i) t) (cell (p i) t) (cell (q i) t))) :
    ∃ s, ∀ i, owner (q i) = rotate s (owner (p i)) := by
  have hc (i : Fin 6) := separate (hl i) (hp i) (hq i) (hs i)
  have hconst : ∃ s, ∀ i, positive (owner (p i)) (owner (q i)) = s := by
    refine alongArcs h hl hi _ (fun i j t he hd => ?_)
    exact senseFromLeaf he hd (hc i) (hc j) (hp i) (hq i) (hp j) (hq j) (hs i t) (hs j t)
      (fun ha => hd.1 (congrArg (fun l => owner (h l)) (hj t ha)))
  obtain ⟨s, hs⟩ := hconst
  refine ⟨s, fun i => ?_⟩
  rw [← hs i, rotatePositive _ _ (hc i).2.2]

end Bfm.Flower
