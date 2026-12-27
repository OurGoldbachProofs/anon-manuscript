module

public import SymmetricTableauxAndCodingBounds.CodMacWilliams

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Coding

open Finset

open Polynomial

/-- Words differing in at least the advertised number of coordinates. -/
def Separated {ι α : Type*} [Fintype ι] [DecidableEq α]
    (C : Finset (ι → α)) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

def volume (n q t : ℕ) : ℕ :=
  ∑ i ∈ range (t + 1), n.choose i * (q - 1) ^ i

variable {ι α : Type*} [Fintype ι]

lemma coeff_product (a : ι → ℤ) (k : ℕ) :
    (∏ i, (1 + C (a i) * X)).coeff k =
      ∑ s ∈ powersetCard k (univ : Finset ι), ∏ i ∈ s, a i := by
  rw [prod_one_add, finsetSum_coeff]
  simp_rw [prod_mul_distrib, prod_const, ← map_prod, coeff_C_mul_X_pow]
  rw [← sum_filter]
  congr 1
  ext s
  simp [mem_powersetCard, eq_comm]

lemma coeff_binomial (a : ℤ) (n k : ℕ) :
    ((1 + C a * X : ℤ[X]) ^ n).coeff k = (n.choose k : ℤ) * a ^ k := by
  have h := coeff_product (fun _ : Fin n => a) k
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  rw [h]
  calc
    _ = ∑ _s ∈ powersetCard k (univ : Finset (Fin n)), a ^ k := by
      exact sum_congr rfl (fun s hs => by rw [(mem_powersetCard.mp hs).2])
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]

variable [DecidableEq α]

lemma distanceProduct (x y : ι → α) :
    (∏ i, if x i = y i then (1 : ℤ[X]) else X) = X ^ hammingDist x y := by
  simpa only [ite_not, one_pow, one_mul, hammingDist] using
    twoWeights (fun i => x i ≠ y i) (1 : ℤ[X]) X

variable [Fintype α]

lemma letter_count (a : α) :
    (∑ b, if a = b then (1 : ℤ[X]) else X) =
      1 + C ((Fintype.card α : ℤ) - 1) * X := by
  have h (b : α) : (if a = b then (1 : ℤ[X]) else X) =
      (if a = b then 1 - X else 0) + X := by split <;> simp
  simp_rw [h]
  rw [sum_add_distrib, Fintype.sum_ite_eq, sum_const, nsmul_eq_mul, card_univ,
    map_sub, map_one, map_natCast]
  ring

variable [DecidableEq ι]

theorem sphereSeries (x : ι → α) :
    (∑ y, (X : ℤ[X]) ^ hammingDist x y) =
      (1 + C ((Fintype.card α : ℤ) - 1) * X) ^ Fintype.card ι := by
  simp_rw [← distanceProduct]
  rw [← Fintype.prod_sum (fun i b => if x i = b then (1 : ℤ[X]) else X)]
  simp_rw [letter_count]
  rw [prod_const, card_univ]

theorem sphere_card [Nonempty α] (x : ι → α) (k : ℕ) :
    (univ.filter fun y => hammingDist x y = k).card =
      (Fintype.card ι).choose k * (Fintype.card α - 1) ^ k := by
  have h := congrArg (fun p : ℤ[X] => p.coeff k) (sphereSeries x)
  rw [finsetSum_coeff, coeff_binomial] at h
  simp_rw [coeff_X_pow, eq_comm (a := k), sum_boole] at h
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (Fintype.card_pos (α := α)), Nat.cast_one]
  exact h

def ball (x : ι → α) (t : ℕ) : Finset (ι → α) :=
  univ.filter fun y => hammingDist x y ≤ t

@[simp] lemma mem_ball {x y : ι → α} {t : ℕ} : y ∈ ball x t ↔ hammingDist x y ≤ t := by
  simp [ball]

theorem ball_card [Nonempty α] (x : ι → α) (t : ℕ) :
    (ball x t).card = volume (Fintype.card ι) (Fintype.card α) t := by
  unfold volume
  simp_rw [← sphere_card x]
  rw [sum_card_fiberwise_eq_card_filter]
  simp [ball]

theorem radialSum [Nonempty α] {R : Type*} [Semiring R] (x : ι → α) (f : ℕ → R) :
    (∑ y, f (hammingDist x y)) =
      ∑ j ∈ range (Fintype.card ι + 1),
        ((((Fintype.card ι).choose j * (Fintype.card α - 1) ^ j : ℕ) : R)) * f j := by
  have h (y : ι → α) (_ : y ∈ univ) : hammingDist x y ∈ range (Fintype.card ι + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le hammingDist_le_card_fintype)
  rw [← sum_fiberwise_of_maps_to' h f]
  simp only [sum_const, nsmul_eq_mul, sphere_card]

end SymmetricTableauxAndCodingBounds.Coding
