module

public import EffectiveMordellWeilBSD.Lattice

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellWeilBSD

theorem pairVariance {n : ℕ} (a : Fin n → ℝ) :
    ∑ i, ∑ j, (a i - a j)^2 =
    2*(n:ℝ)*(∑ i, a i ^ 2) - 2*(∑ i, a i)^2 := by
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul]
  simp only [← Finset.mul_sum]
  ring

/-- The finite packing inequality for the Blichfeldt weight
1 - |x|²/2 on a ball of radius sqrt(2), with separation two. -/
theorem blichfeldtWeight {n r : ℕ} (x : Fin n → Fin r → ℝ)
    (sep : ∀ i j, i ≠ j → 4 ≤ ∑ k, (x i k - x j k)^2) :
    ∑ i, (1 - (∑ k, x i k ^ 2)/2) ≤ 1 := by
  by_cases hz : n = 0
  · subst n; simp
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have low : (n:ℝ)*n*4 - n*4 ≤ ∑ i, ∑ j, ∑ k, (x i k-x j k)^2 := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, ((4:ℝ) - if i=j then 4 else 0) := by
        simp [Finset.sum_sub_distrib]; ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        by_cases h : i = j
        · subst j; simp
        · simpa [h] using sep i j h
  have high : ∑ i, ∑ j, ∑ k, (x i k-x j k)^2 ≤
      2*(n:ℝ)*(∑ i, ∑ k, x i k ^ 2) := by
    calc
      _ = ∑ k, ∑ i, ∑ j, (x i k - x j k)^2 := by
        rw [← Finset.sum_comm (f := fun i k => ∑ j, (x i k-x j k)^2)]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ ∑ k, 2*(n:ℝ)*(∑ i, x i k ^ 2) := by
        apply Finset.sum_le_sum
        intro k _
        rw [pairVariance (fun i => x i k)]
        exact sub_le_self _ (by positivity)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
  rw [Finset.sum_sub_distrib,Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  apply le_of_mul_le_mul_left _ hp
  linarith only [low.trans high]

/-- The averaging input only asserts existence of a translate with
weight above its threshold if its mean exceeds one. -/
def TranslateMean {r : ℕ} {X : Type*} (E : X → Fin r → ℝ) (D K : ℝ) : Prop :=
  ∀ w : Fin r → ℝ, (∀ i, 0 < w i) → K*D*(∏ i, w i) < 1 →
  ∃ n : ℕ, ∃ x : Fin n → Fin r → ℝ,
    1 < ∑ i, (1 - (∑ k, x i k ^ 2)/2) ∧
    ∀ i j, i ≠ j → ∃ y, (∑ k, (x i k-x j k)^2) = 4*∑ k, E y k*w k

theorem blichfeldtProduct {r : ℕ} {X : Type*} {E : X → Fin r → ℝ} {μ : Fin r → ℝ}
    {D K : ℝ} (f : Flag E μ) (mean : TranslateMean E D K) : ∏ i, μ i ≤ K*D := by
  apply minkowskiSecond f
  intro w hw h
  by_contra! hlt
  obtain ⟨n,x,hx,diff⟩ := mean w hw hlt
  refine (not_lt_of_ge (blichfeldtWeight x ?_)) hx
  intro i j hij
  obtain ⟨y,hy⟩ := diff i j hij
  rw [hy]
  linarith only [h y]

#print axioms pairVariance
#print axioms blichfeldtWeight
#print axioms blichfeldtProduct

end EffectiveMordellWeilBSD
