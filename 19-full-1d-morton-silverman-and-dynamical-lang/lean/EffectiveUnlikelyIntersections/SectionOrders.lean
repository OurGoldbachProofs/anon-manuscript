import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveUnlikelyIntersections.SectionOrders

variable {B : Type*} {A : B → Type*} [∀ t, AddCommGroup (A t)]

def TorsionOrderBound (σ : ∀ t, A t) (degree : B → ℕ) (bound : ℕ → ℕ) : Prop :=
  ∀ t, IsOfFinAddOrder (σ t) → addOrderOf (σ t) ≤ bound (degree t)

def MultiplicationZeros (σ : ∀ t, A t) (Z : ℕ → Finset B) : Prop :=
  ∀ t n, 0 < n → (t ∈ Z n ↔ n • σ t = 0)

def TorsionEstimate (g D H N : ℕ) : Prop :=
  N ≤ ((6*g)^8 * D * max D H)^g

def FieldCost (g D H : ℕ) : ℕ :=
  ((6*g)^8 * D * max D H)^g

theorem height_to_degree {g D H N : ℕ} (h : TorsionEstimate g D H N)
    (hd : 1 ≤ D) (hh : 1 ≤ H) :
    N ≤ ((6*g)^8 * H)^g * D^(2*g) := by
  rw [pow_mul, ← mul_pow]
  refine le_trans h (Nat.pow_le_pow_left ?_ g)
  have hb : max D H ≤ H * D := max_le
    (Nat.le_mul_of_pos_left _ hh) (Nat.le_mul_of_pos_right _ hd)
  calc
    _ ≤ (6*g)^8 * D * (H * D) := Nat.mul_le_mul_left _ hb
    _ = (6*g)^8 * H * D^2 := by ring

theorem torsion_locus {σ : ∀ t, A t} {Z : ℕ → Finset B}
    (hz : MultiplicationZeros σ Z) (t : B) (N : ℕ) :
    (IsOfFinAddOrder (σ t) ∧ addOrderOf (σ t) ≤ N) ↔
      ∃ n ∈ Finset.Icc 1 N, t ∈ Z n := by
  constructor
  · rintro ⟨h, hN⟩
    have hp := h.addOrderOf_pos
    exact ⟨_, Finset.mem_Icc.mpr ⟨hp, hN⟩,
      (hz t _ hp).mpr (addOrderOf_nsmul_eq_zero (σ t))⟩
  · rintro ⟨n, hn, hm⟩
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
    have he := (hz t n hn₁).mp hm
    have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
    exact ⟨addOrderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hd hn₁),
      (addOrderOf_le_of_nsmul_eq_zero hn₁ he).trans hn₂⟩

theorem simultaneous_count [DecidableEq B] {σ : ∀ t, A t}
    {Z : ℕ → Finset B} {degree : B → ℕ} {bound : ℕ → ℕ} {D : ℕ}
    (hb : TorsionOrderBound σ degree bound) (hz : MultiplicationZeros σ Z)
    (mono : Monotone bound) (X : Finset B)
    (deg : ∀ t ∈ X, degree t ≤ D) (tor : ∀ t ∈ X, IsOfFinAddOrder (σ t)) :
    X.card ≤ ∑ n ∈ Finset.Icc 1 (bound D), (Z n).card := by
  apply le_trans _ (Finset.card_biUnion_le (t := Z))
  apply Finset.card_le_card
  intro t ht
  have h := tor t ht
  exact Finset.mem_biUnion.mpr ((torsion_locus hz t _).mp
    ⟨h, (hb t h).trans (mono (deg t ht))⟩)

theorem product_bound {g H D N n : ℕ} (hn : n ≤ D)
    (hb : TorsionEstimate g n H N) : N ≤ FieldCost g D H := by
  exact le_trans hb (Nat.pow_le_pow_left
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) (max_le_max hn le_rfl)) _)


theorem dependent_pair {G : Type*} [AddCommGroup G] {x : G} (n : ℕ) :
    (n • x = 0 ∧ n • (-x) = 0) ↔ n • x = 0 := by
  simp

theorem two_reductions {N p q a b : ℕ} (hpq : Nat.Coprime p q)
    (ha : N ∣ a * p) (hb : N ∣ b * q) : N ∣ a * b := by
  have h₁ : N ∣ a * b * p := by
    rw [mul_right_comm]
    exact dvd_mul_of_dvd_left ha b
  have h₂ : N ∣ a * b * q := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right hb a
  have h := Nat.dvd_gcd h₁ h₂
  rwa [Nat.gcd_mul_left, hpq, mul_one] at h

end EffectiveUnlikelyIntersections.SectionOrders

#print axioms EffectiveUnlikelyIntersections.SectionOrders.height_to_degree
#print axioms EffectiveUnlikelyIntersections.SectionOrders.torsion_locus
#print axioms EffectiveUnlikelyIntersections.SectionOrders.simultaneous_count
#print axioms EffectiveUnlikelyIntersections.SectionOrders.product_bound
#print axioms EffectiveUnlikelyIntersections.SectionOrders.dependent_pair
#print axioms EffectiveUnlikelyIntersections.SectionOrders.two_reductions
