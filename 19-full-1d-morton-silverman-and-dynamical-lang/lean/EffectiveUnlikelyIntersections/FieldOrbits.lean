import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveUnlikelyIntersections.FieldOrbits

variable {T X : Type*}

def OrbitSmall (f : X → X) (a : X) (S : Finset X) : Prop :=
  ∀ n : ℕ, f^[n] a ∈ S

def UniformSmallPoints (height : T → X → ℝ)
    (scale : T → ℝ) (field : T → Set X) (c : ℝ) (N : ℕ) : Prop :=
  ∀ t (S : Finset X), (∀ x ∈ S, x ∈ field t ∧ height t x ≤ c * scale t) →
    S.card ≤ N

def CollisionFibres (f : T → X → X) (a : T → X)
    (Z : ℕ → ℕ → Finset T) : Prop :=
  ∀ t i j, i ≠ j → (f t)^[i] (a t) = (f t)^[j] (a t) → t ∈ Z i j

theorem orbit_repeat [DecidableEq X] {f : X → X} {a : X} {N : ℕ}
    (small : ((Finset.range (N+1)).image fun i => f^[i] a).card ≤ N) :
    ∃ i ∈ Finset.range (N+1), ∃ j ∈ Finset.range (N+1),
      i ≠ j ∧ f^[i] a = f^[j] a := by
  apply Finset.exists_ne_map_eq_of_card_image_lt (f := fun i => f^[i] a)
  rw [Finset.card_range]
  exact Nat.lt_succ_of_le small

theorem repeat_from_heights {f : T → X → X} {a : T → X}
    {h : T → X → ℝ} {s : T → ℝ} {K : T → Set X} {c : ℝ} {N : ℕ}
    (hu : UniformSmallPoints h s K c N)
    (hc : 0 ≤ c) (t : T) (hs : 0 ≤ s t)
    (rat : ∀ i : ℕ, (f t)^[i] (a t) ∈ K t)
    (zero : ∀ i : ℕ, h t ((f t)^[i] (a t)) = 0) :
    ∃ i ∈ Finset.range (N+1), ∃ j ∈ Finset.range (N+1),
      i ≠ j ∧ (f t)^[i] (a t) = (f t)^[j] (a t) := by
  classical
  apply orbit_repeat
  apply hu
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨rat i, (zero i).le.trans (mul_nonneg hc hs)⟩

theorem count_by_portraits [DecidableEq T] {f : T → X → X} {a : T → X}
    {Z : ℕ → ℕ → Finset T} (hz : CollisionFibres f a Z) (Y : Finset T)
    {N : ℕ} (repeatAt : ∀ t ∈ Y,
        ∃ i ∈ Finset.range (N+1), ∃ j ∈ Finset.range (N+1),
          i ≠ j ∧ (f t)^[i] (a t) = (f t)^[j] (a t)) :
    Y.card ≤ ∑ i ∈ Finset.range (N+1), ∑ j ∈ Finset.range (N+1), (Z i j).card := by
  let U := Finset.range (N+1)
  refine le_trans (b := (U.biUnion fun i => U.biUnion (Z i)).card) ?_ ?_
  · apply Finset.card_le_card
    intro t ht
    obtain ⟨i, hi, j, hj, hne, eq⟩ := repeatAt t ht
    exact Finset.mem_biUnion.mpr ⟨i, hi,
      Finset.mem_biUnion.mpr ⟨j, hj, hz t i j hne eq⟩⟩
  · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
      Finset.card_biUnion_le)

theorem projection_bound {K : Type*} (S : Finset K) (π : K → T)
    {C : ℕ} (h : S.card ≤ C) (Y : Finset T)
    (lift : ∀ t ∈ Y, ∃ x ∈ S, π x = t) : Y.card ≤ C :=
  (Finset.card_le_card_of_surjOn π lift).trans h

end EffectiveUnlikelyIntersections.FieldOrbits

#print axioms EffectiveUnlikelyIntersections.FieldOrbits.orbit_repeat
#print axioms EffectiveUnlikelyIntersections.FieldOrbits.repeat_from_heights
#print axioms EffectiveUnlikelyIntersections.FieldOrbits.count_by_portraits
#print axioms EffectiveUnlikelyIntersections.FieldOrbits.projection_bound
