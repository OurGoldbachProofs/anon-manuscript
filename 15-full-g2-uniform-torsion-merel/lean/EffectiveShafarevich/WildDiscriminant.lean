import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveShafarevich.WildDiscriminant

/-! Local different estimates, including wildly ramified primes. -/
variable {I F : Type*}

def LocalDifferent (e f delta ord : I → ℕ) (baseIndex : ℕ) (places : Finset I) : Prop :=
  ∀ i ∈ places, 0 < e i ∧ 0 < f i ∧ delta i ≤ e i - 1 + e i * baseIndex * ord i

def HermiteMinkowski (degree disc : F → ℕ) (listOf : ℕ → ℕ → Finset F) : Prop :=
  ∀ n b L, degree L ≤ n → disc L ≤ b → L ∈ listOf n b

theorem weighted_different {e f delta ord : I → ℕ} {s : Finset I} {eBase n t : ℕ}
    (localBound : LocalDifferent e f delta ord eBase s)
    (logBound : ∀ i ∈ s, ord i ≤ t)
    (degree : ∑ i ∈ s, f i * e i = n) :
    ∑ i ∈ s, f i * delta i ≤ n * (1 + eBase * t) := by
  rw [← degree, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  refine (localBound i hi).2.2.trans ?_
  calc
    _ ≤ e i + e i * eBase * t :=
      Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_left _ (logBound i hi))
    _ = _ := by ring

theorem rational_fibre {e f a : I → ℕ} {s : Finset I} {n D t : ℕ}
    (ram : ∀ i ∈ s, 1 ≤ e i)
    (loc : ∀ i ∈ s, a i ≤ n * (1 + e i * t))
    (deg : ∑ i ∈ s, f i * e i = D) :
    ∑ i ∈ s, f i * a i ≤ D * (n * (1 + t)) := by
  rw [← deg, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  exact (loc i hi).trans ((Nat.mul_le_mul_left n
    (Nat.add_le_add_right (ram i hi) (e i * t))).trans_eq (by ring))

theorem field_search {degree disc : F → ℕ} {listOf : ℕ → ℕ → Finset F}
    (hm : HermiteMinkowski degree disc listOf) {M D n base norm R : ℕ} {L : F}
    (deg : degree L = n * D) (tower : disc L = base ^ n * norm)
    (pos : 1 ≤ base) (rel : n ≤ M) (hnorm : norm ≤ R) :
    L ∈ listOf (M * D) (base ^ M * R) := by
  apply hm
  · rw [deg]
    exact Nat.mul_le_mul_right D rel
  · rw [tower]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right pos rel) hnorm

theorem transfer {dSmall dLarge countSmall countLarge loss : ℝ}
    (contact : countSmall ≤ countLarge + loss)
    (different : dSmall + loss ≤ dLarge) :
    dSmall + countSmall ≤ dLarge + countLarge := by
  linarith

theorem base_change_cost {stable actual dK dL bound : ℝ} {g : ℕ}
    (conductor : actual - stable ≤ g * (dL - dK))
    (tower : dL ≤ dK + bound) :
    actual ≤ stable + g * bound := by
  linarith only [conductor, mul_le_mul_of_nonneg_left
    (show dL - dK ≤ bound by linarith) (Nat.cast_nonneg (α := ℝ) g)]

end EffectiveShafarevich.WildDiscriminant

#print axioms EffectiveShafarevich.WildDiscriminant.weighted_different
#print axioms EffectiveShafarevich.WildDiscriminant.rational_fibre
#print axioms EffectiveShafarevich.WildDiscriminant.field_search
#print axioms EffectiveShafarevich.WildDiscriminant.transfer
#print axioms EffectiveShafarevich.WildDiscriminant.base_change_cost
