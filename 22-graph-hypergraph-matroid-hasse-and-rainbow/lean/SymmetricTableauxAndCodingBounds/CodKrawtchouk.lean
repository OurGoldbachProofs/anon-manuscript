module

public import SymmetricTableauxAndCodingBounds.CodVolumes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Coding

open Finset

open Polynomial

/-- Integral values on the distance grid, indexed by length, alphabet, level and distance. -/
noncomputable def Kraw (n q k x : ℕ) : ℤ :=
  ((1 - X : ℤ[X]) ^ x * (1 + C ((q : ℤ) - 1) * X) ^ (n - x)).coeff k

theorem kraw_choose (n q k x : ℕ) :
    Kraw n q k x =
      ∑ j ∈ range (k + 1), ((x.choose j : ℤ) * (-1) ^ j) *
        (((n - x).choose (k - j) : ℤ) * ((q : ℤ) - 1) ^ (k - j)) := by
  unfold Kraw
  rw [show (1 - X : ℤ[X]) = 1 + C (-1) * X by simp [sub_eq_add_neg],
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((1 + C (-1) * X : ℤ[X]) ^ x).coeff i *
        ((1 + C ((q : ℤ) - 1) * X : ℤ[X]) ^ (n - x)).coeff j) k]
  simp_rw [coeff_binomial]

theorem kraw_generating (n q x : ℕ) (hx : x ≤ n) :
    (∑ k ∈ range (n + 1), C (Kraw n q k x) * X ^ k) =
      (1 + C ((q : ℤ) - 1) * X) ^ (n - x) * (1 - X) ^ x := by
  rw [mul_comm ((1 + _) ^ _)]
  refine (as_sum_range_C_mul_X_pow' _ ?_).symm
  apply Nat.lt_succ_of_le
  have a : (1 - X : ℤ[X]).natDegree ≤ 1 := (natDegree_sub_le ..).trans (by simp)
  have b : (1 + C ((q : ℤ) - 1) * X).natDegree ≤ 1 := by
    refine (natDegree_add_le ..).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le ..).trans (by simp)
  refine natDegree_mul_le.trans ?_
  conv_rhs => rw [← Nat.add_sub_of_le hx]
  exact add_le_add (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left x a))
    (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (n - x) b))

@[simp] lemma kraw_zero (n q x : ℕ) : Kraw n q 0 x = 1 := by
  simp [Kraw, coeff_zero_eq_eval_zero]

lemma kraw_diagonal (n q k : ℕ) :
    Kraw n q k 0 = (n.choose k : ℤ) * ((q : ℤ) - 1) ^ k := by
  simp only [Kraw, pow_zero, one_mul, Nat.sub_zero, coeff_binomial]

variable {ι α : Type*} [Fintype α] [DecidableEq α]

def contrast (x y : α) : ℤ := (if x = y then (Fintype.card α : ℤ) else 0) - 1

lemma contrast_sum (x : α) : (∑ y, contrast x y) = 0 := by
  simp [contrast, sum_sub_distrib]

lemma contrast_gram (x z : α) :
    (∑ y, contrast x y * contrast z y) = (Fintype.card α : ℤ) * contrast x z := by
  have h (y : α) : contrast x y * contrast z y =
      (if z = y then (Fintype.card α : ℤ) * contrast x y else 0) - contrast x y := by
    unfold contrast
    split_ifs <;> ring
  simp_rw [h]
  rw [sum_sub_distrib, Fintype.sum_ite_eq, contrast_sum, sub_zero]

def layer (s : Finset ι) (x y : ι → α) : ℤ := ∏ i ∈ s, contrast (x i) (y i)

variable [Fintype ι]

theorem kraw_layers (x y : ι → α) (k : ℕ) :
    Kraw (Fintype.card ι) (Fintype.card α) k (hammingDist x y) =
      ∑ s ∈ powersetCard k (univ : Finset ι), layer s x y := by
  have h (i : ι) : 1 + C (contrast (x i) (y i)) * X =
      if x i ≠ y i then 1 - X else 1 + C ((Fintype.card α : ℤ) - 1) * X := by
    by_cases he : x i = y i <;> simp [contrast, he, sub_eq_add_neg]
  have h' := coeff_product (fun i => contrast (x i) (y i)) k
  simp_rw [h] at h'
  rw [twoWeights, mul_comm] at h'
  exact h'

variable [DecidableEq ι]

lemma layer_gram (s t : Finset ι) (x z : ι → α) :
    (∑ y, layer s x y * layer t z y) =
      if s = t then (Fintype.card α : ℤ) ^ Fintype.card ι * layer s x z else 0 := by
  let a (u : Finset ι) (w : ι → α) (i : ι) (b : α) :=
    if i ∈ u then contrast (w i) b else 1
  have ht (u : Finset ι) (w y : ι → α) : layer u w y = ∏ i, a u w i (y i) := by
    simp only [a, prod_ite_mem, univ_inter, layer]
  simp_rw [ht, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => a s x i b * a t z i b)]
  split
  next e =>
    subst t
    rw [← card_univ (α := ι), ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s
    · simp only [a, hi, ↓reduceIte, contrast_gram]
    · simp [a, hi]
  next ne =>
    have h : ¬ ∀ i, i ∈ s ↔ i ∈ t := fun h' => ne (Finset.ext h')
    push Not at h
    obtain ⟨i, hi⟩ := h
    refine prod_eq_zero (mem_univ i) ?_
    by_cases hs : i ∈ s <;> by_cases ht' : i ∈ t <;>
      simp [a, hs, ht', contrast_sum] at hi ⊢

theorem kraw_gram (x z : ι → α) (k l : ℕ) :
    (∑ y, Kraw (Fintype.card ι) (Fintype.card α) k (hammingDist x y) *
      Kraw (Fintype.card ι) (Fintype.card α) l (hammingDist z y)) =
      if k = l then (Fintype.card α : ℤ) ^ Fintype.card ι *
        Kraw (Fintype.card ι) (Fintype.card α) k (hammingDist x z) else 0 := by
  simp_rw [kraw_layers, sum_mul_sum]
  rw [sum_comm]
  have g (s : Finset ι) (hs : s ∈ powersetCard k univ) :
      (∑ y, ∑ t ∈ powersetCard l univ, layer s x y * layer t z y) =
        if k = l then (Fintype.card α : ℤ) ^ Fintype.card ι * layer s x z else 0 := by
    rw [sum_comm]
    simp_rw [layer_gram]
    rw [sum_ite_eq]
    simp only [mem_powersetCard, subset_univ, true_and, (mem_powersetCard.mp hs).2]
  rw [sum_congr rfl g, sum_ite_irrel, ← mul_sum, sum_const_zero]

theorem kraw_orthogonality (n q k l : ℕ) (hq : 0 < q) :
    (∑ i ∈ range (n + 1), (((n.choose i * (q - 1) ^ i : ℕ) : ℤ)) *
      (Kraw n q k i * Kraw n q l i)) =
      if k = l then (q : ℤ) ^ n * ((n.choose k : ℤ) * ((q : ℤ) - 1) ^ k) else 0 := by
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let x : Fin n → Fin q := fun _ => 0
  have h := radialSum x (fun i => Kraw n q k i * Kraw n q l i)
  simp only [Fintype.card_fin] at h
  rw [← h]
  simpa only [Fintype.card_fin, hammingDist_self, kraw_diagonal] using kraw_gram x x k l

noncomputable def dualMass (C : Finset (ι → α)) (k : ℕ) : ℤ :=
  ∑ x ∈ C, ∑ z ∈ C, Kraw (Fintype.card ι) (Fintype.card α) k (hammingDist x z)

theorem dualMass_square (C : Finset (ι → α)) (k : ℕ) :
    (Fintype.card α : ℤ) ^ Fintype.card ι * dualMass C k =
      ∑ y, (∑ x ∈ C, Kraw (Fintype.card ι) (Fintype.card α) k (hammingDist x y)) ^ 2 := by
  let f (x y : ι → α) := Kraw (Fintype.card ι) (Fintype.card α) k (hammingDist x y)
  have e (x z : ι → α) : (Fintype.card α : ℤ) ^ Fintype.card ι * f x z =
      ∑ y, f x y * f z y := by simpa only [f, ↓reduceIte] using (kraw_gram x z k k).symm
  change _ * (∑ x ∈ C, ∑ z ∈ C, f x z) = ∑ y, (∑ x ∈ C, f x y) ^ 2
  simp_rw [mul_sum, e, sq, sum_mul_sum]
  rw [sum_comm (s := univ)]
  exact sum_congr rfl (fun x _ => sum_comm)

theorem dualMass_nonneg [Nonempty α] (C : Finset (ι → α)) (k : ℕ) :
    0 ≤ dualMass C k := by
  have h : 0 < (Fintype.card α : ℤ) ^ Fintype.card ι := by positivity
  apply nonneg_of_mul_nonneg_right _ h
  rw [dualMass_square]
  exact sum_nonneg fun _ _ => sq_nonneg _

end SymmetricTableauxAndCodingBounds.Coding
