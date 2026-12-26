import GraphMatroidUltimateCore.FrequencyDigit

/-!
Counting labeled choices independently in each row. A predicate on the
labels allows the same formula to count restrictions to points and lines.
-/

noncomputable section
namespace GraphMatroidUltimate

open Finset Equiv
open scoped Classical

variable {p : ℕ} {Y : Type*}
local notation "K" => ZMod p

def frequencyI (P : Prop) : ℤ := if P then 1 else 0

theorem frequencyI_and (P Q : Prop) : frequencyI (P ∧ Q) = frequencyI P * frequencyI Q := by
  by_cases h : P <;> simp [frequencyI, h]

theorem frequencyI_card {X : Type*} [Fintype X] (P : X → Prop) :
    (∑ x, frequencyI (P x)) = (Nat.card {x // P x} : ℤ) := by
  simp only [frequencyI, sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem frequencyI_eq {X : Type*} [Fintype X] (x : X) :
    ∑ y, frequencyI (x = y) = 1 := by
  simp [frequencyI]

variable [Fintype Y]

def frequencyHist (q : Y → K) (U : Y → Prop) (t : K) : ℤ :=
  ∑ y, frequencyI (q y = t ∧ U y)

theorem frequencyHist_value (q : Y → K) (U : Y → Prop) (t : K) :
    frequencyHist q U t = (Nat.card {y // q y = t ∧ U y} : ℤ) :=
  frequencyI_card _

variable [Fact p.Prime]

theorem frequencyI_prod {X : Type*} [Fintype X] (P : X → Prop) :
    (∏ i, frequencyI (P i)) = frequencyI (∀ i, P i) := by
  by_cases h : ∀ i, P i
  · rw [show frequencyI (∀ i, P i) = 1 by simp [frequencyI, h]]
    exact prod_eq_one (fun i _ => by simp [frequencyI, h i])
  · rw [show frequencyI (∀ i, P i) = 0 by simp [frequencyI, h]]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (by simp [frequencyI, hi])

theorem frequencyHist_total (q : Y → K) (U : Y → Prop) :
    ∑ t, frequencyHist q U t = ∑ y, frequencyI (U y) := by
  unfold frequencyHist
  rw [sum_comm]
  simp only [frequencyI_and, ← sum_mul, frequencyI_eq, one_mul]

def frequencySelect (q : Y → K) (w : (K → Y) → ℤ) : ℤ :=
  ∑ xy : FrequencyPair p × (K → Y),
    frequencyI (∀ i, q (xy.2 i) = frequencyWord xy.1 i) * w xy.2

theorem frequencySelect_card (q : Y → K) (P : (K → Y) → Prop) :
    frequencySelect q (fun y => frequencyI (P y)) =
      (Nat.card {xy : FrequencyPair p × (K → Y) //
        (∀ i, q (xy.2 i) = frequencyWord xy.1 i) ∧ P xy.2} : ℤ) := by
  simp only [frequencySelect, ← frequencyI_and, frequencyI_card]

theorem frequencyLabel_count (q : Y → K) (U : Y → Prop) :
    frequencySum (frequencyHist q U) =
      frequencySelect q (fun y => frequencyI (∀ i, U (y i))) := by
  rw [frequencySelect, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  unfold frequencyHist
  rw [Fintype.prod_sum (κ := fun _ : K => Y)
    (fun i y => frequencyI (q y = frequencyWord x i ∧ U y))]
  refine sum_congr rfl fun y _ => ?_
  rw [frequencyI_prod, ← frequencyI_and, forall_and]

/-- Formula for unrestricted label orbits, with both permutations unpointed. -/
theorem frequencyLabel_all (q : Y → K) :
    frequencySum (frequencyHist q (fun _ => True)) =
      (Nat.card {xy : FrequencyPair p × (K → Y) //
        ∀ i, q (xy.2 i) = frequencyWord xy.1 i} : ℤ) := by
  rw [frequencyLabel_count, frequencySelect_card]
  simp

theorem frequencyLabel_square (q : Y → K) (U : Y → Prop)
    (h : ∑ y, frequencyI (U y) = p) :
    (p : ℤ)^2 ∣ frequencySum (frequencyHist q U) :=
  frequencyMass _ ((frequencyHist_total q U).trans h)

theorem frequencyLabel_affine (q : Y → K) (U : Y → Prop) (a b : K) (ha : a ≠ 0) :
    frequencySum (frequencyHist (fun y => a*q y+b) U) =
      frequencySum (frequencyHist q U) := by
  rw [← frequencyAffine (frequencyHist (fun y => a*q y+b) U) a b ha]
  have h : (fun t => frequencyHist (fun y => a*q y+b) U (a*t+b)) = frequencyHist q U := by
    funext t
    unfold frequencyHist
    simp only [add_left_inj, mul_right_inj' ha]
  rw [h]

end GraphMatroidUltimate
