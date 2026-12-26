import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace HigherDimDynamics.ProductVojtaPN

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Both heights are the Segre height. The truncated count is one
union in the generated field, including the different correction. -/
structure TruncatedInput (Ω R : Type*) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] where
  segre : Ω → R
  disc : R
  trunc : Ω → R
  constant : R
  exceptional : Ω → Prop
  outside : ∀ u, ¬ exceptional u →
    segre u ≤ disc + trunc u + segre u / 2 + constant

/-- Selecting uniformly from the successful part of the product grid. -/
theorem gridAverage {Ω : Type*} (pool good : Finset Ω)
    (cost : Ω → R) (nn : ∀ x ∈ pool, 0 ≤ cost x)
    (sub : good ⊆ pool) (nonempty : good.Nonempty)
    {L : R} (budget : ∑ x ∈ pool, cost x ≤ (good.card : R) * L) :
    ∃ x ∈ good, cost x ≤ L := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => nn i hi)
  apply Finset.exists_le_of_sum_le nonempty
  simpa only [Finset.sum_const, nsmul_eq_mul] using h.trans budget

/-- In each determinant expansion at most low columns can have
order below t. The estimate also covers a singular reduction. -/
theorem filtration {r low t : ℕ} (w : Fin r → ℕ)
    (few : (Finset.univ.filter fun i => w i < t).card ≤ low) :
    (r-low)*t ≤ ∑ i, w i := by
  let s := Finset.univ.filter fun i => ¬ w i < t
  have hs : r-low ≤ s.card := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin r => w i < t)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    unfold s
    omega
  calc
    _ ≤ s.card*t := Nat.mul_le_mul_right _ hs
    _ = ∑ _i ∈ s, t := by simp
    _ ≤ ∑ i ∈ s, w i := Finset.sum_le_sum fun i hi =>
      le_of_not_gt (Finset.mem_filter.mp hi).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun _ _ _ => Nat.zero_le _)

/-- A lower bound for each dense contact gives a bound on their union. -/
theorem denseWeight {V : Type*} (s : Finset V) (weight order : V → R)
    {L A : R} (loc : ∀ v ∈ s, L * weight v ≤ order v)
    (det : ∑ v ∈ s, order v ≤ A) :
    L * ∑ v ∈ s, weight v ≤ A := by
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum loc).trans det

theorem gridObstruction {Ω : Type*} (v : TruncatedInput Ω R)
    (pool good : Finset Ω) (cost : Ω → R) {L common target : R}
    (nn : ∀ x ∈ pool, 0 ≤ cost x) (sub : good ⊆ pool) (ne : good.Nonempty)
    (budget : ∑ x ∈ pool, cost x ≤ (good.card : R) * L)
    (avoid : ∀ x ∈ good, ¬ v.exceptional x)
    (high : ∀ x ∈ good, target ≤ v.segre x)
    (split : ∀ x ∈ good, v.trunc x ≤ common + cost x) :
    target ≤ 2 * (v.disc + common + L + v.constant) := by
  obtain ⟨x,hx,hc⟩ := gridAverage pool good cost nn sub ne budget
  have hv := v.outside x (avoid x hx)
  linarith only [hv, high x hx, split x hx, hc]

theorem denseThreshold {r L t low c : ℕ}
    (pop : L ≤ c*r) (rank : 2*low ≤ r) :
    L*t ≤ 2*c*((r-low)*t) := by
  have h : r ≤ 2*(r-low) := by omega
  calc
    _ ≤ (c*r)*t := Nat.mul_le_mul_right _ pop
    _ ≤ (c*(2*(r-low)))*t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = _ := by ring

#print axioms gridAverage
#print axioms filtration
#print axioms denseWeight
#print axioms gridObstruction
#print axioms denseThreshold
end HigherDimDynamics.ProductVojtaPN
