import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Minor

open Matrix Finset

open scoped Pointwise
variable {A : Type*} [CommRing A] {ι : Type*}

/-- One rank-two split of the quadrics. -/
theorem alternating_triple (b c : ι → A) (h₂ : IsUnit (2 : A))
    (h : ∀ i j, b i * c j + b j * c i = 0) (i j l : ι) :
    b i * b j * c l = 0 := by
  apply h₂.mul_right_inj.mp
  rw [mul_zero]
  linear_combination b i * h j l + b j * h i l - b l * h i j

theorem alternating_product (b c : ι → A) (h₂ : IsUnit (2 : A))
    (h : ∀ i j, b i * c j + b j * c i = 0) :
    Ideal.span (Set.range b) ^ 2 * Ideal.span (Set.range c) = ⊥ := by
  rw [pow_two, Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_eq_bot]
  intro x hx
  obtain ⟨y, hy, _, ⟨l, rfl⟩, rfl⟩ := Set.mem_mul.mp hx
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := Set.mem_mul.mp hy
  exact alternating_triple b c h₂ h i j l

/-- The hypotheses retain the degree of the complementary factor in every
ideal inclusion. -/
theorem two_ideals (I J K : Ideal A) {s : ℕ} (hs : 1 ≤ s)
    (hJ : I ^ s ≤ J * I ^ (s - 1)) (hK : I ^ s ≤ K * I ^ (s - 1))
    (hJK : I ^ (s - 1) ≤ (J ⊔ K) * I ^ (s - 2))
    (hL : J ^ 2 * K = ⊥) (hR : J * K ^ 2 = ⊥) :
    I ^ (s + 1) = ⊥ := by
  have hz : J * K * (J ⊔ K) = ⊥ := by
    rw [Ideal.mul_sup, mul_right_comm J K J, ← pow_two, mul_assoc J K K, ← pow_two,
      hL, hR, sup_idem]
  refine eq_bot_iff.mpr ?_
  calc
    _ = I ^ s * I := pow_succ I s
    _ ≤ J * I ^ (s - 1) * I := Ideal.mul_mono_left hJ
    _ = J * I ^ s := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hs]
    _ ≤ J * (K * I ^ (s - 1)) := Ideal.mul_mono_right hK
    _ = J * K * I ^ (s - 1) := (mul_assoc _ _ _).symm
    _ ≤ J * K * ((J ⊔ K) * I ^ (s - 2)) := Ideal.mul_mono_right hJK
    _ = ⊥ := by rw [← mul_assoc, hz, Ideal.bot_mul]

theorem split_step (I : Ideal A) (b c : ι → A) (h₂ : IsUnit (2 : A))
    (h : ∀ i j, b i * c j + b j * c i = 0) {s : ℕ} (hs : 1 ≤ s)
    (hb : I ^ s ≤ Ideal.span (Set.range b) * I ^ (s - 1))
    (hc : I ^ s ≤ Ideal.span (Set.range c) * I ^ (s - 1))
    (hbc : I ^ (s - 1) ≤ (Ideal.span (Set.range b) ⊔ Ideal.span (Set.range c)) * I ^ (s - 2)) :
    I ^ (s + 1) = ⊥ := by
  apply two_ideals I _ _ hs hb hc hbc (alternating_product b c h₂ h)
  rw [mul_comm]
  apply alternating_product c b h₂
  intro i j
  rw [mul_comm, mul_comm (c j)]
  exact h j i

end TensorRigidity.Minor
