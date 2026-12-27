module

public import SymmetricTableauxAndCodingBounds.CodKrawtchouk

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Coding

open Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

section Distribution
variable [Fintype α]

/-- Normalization by the size of a nonempty code, extended by zero for the empty code. -/
noncomputable def dualDistribution (C : Finset (ι → α)) (k : ℕ) : ℚ :=
  (dualMass C k : ℚ) / C.card

lemma dualMass_zero (C : Finset (ι → α)) : dualMass C 0 = (C.card : ℤ) ^ 2 := by
  simp [dualMass, sq]

variable [DecidableEq ι] [Nonempty α]

theorem dualDistribution_nonneg (C : Finset (ι → α)) (k : ℕ) :
    0 ≤ dualDistribution C k :=
  div_nonneg (Int.cast_nonneg (dualMass_nonneg C k)) (Nat.cast_nonneg _)

end Distribution

section Certificates
variable {R : Type*} [Field R]

noncomputable def expansion (n q : ℕ) (a : ℕ → R) (x : ℕ) : R :=
  ∑ k ∈ range (n + 1), a k * (Kraw n q k x : R)

lemma total_expansion [Fintype α] (C : Finset (ι → α)) (a : ℕ → R) :
    (∑ x ∈ C, ∑ y ∈ C, expansion (Fintype.card ι) (Fintype.card α) a (hammingDist x y)) =
      ∑ k ∈ range (Fintype.card ι + 1), a k * (dualMass C k : R) := by
  simp only [expansion, dualMass, Int.cast_sum, mul_sum]
  rw [sum_comm (s := range _)]
  exact sum_congr rfl fun _ _ => sum_comm

variable [LinearOrder R] [IsStrictOrderedRing R]

lemma diagonal_majorant {C : Finset (ι → α)} {d : ℕ} (sep : Separated C d)
    (f : ℕ → R) (hf : ∀ j, 0 < j → d ≤ j → j ≤ Fintype.card ι → f j ≤ 0) :
    (∑ x ∈ C, ∑ y ∈ C, f (hammingDist x y)) ≤ (C.card : R) * f 0 := by
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro x hx
  conv_rhs => rw [← sum_ite_eq_of_mem C x (fun _ => f 0) hx]
  refine sum_le_sum fun y hy => ?_
  split
  next e => simp [e]
  next ne => exact hf _ (hammingDist_pos.mpr ne) (sep x hx y hy ne) hammingDist_le_card_fintype

variable [Fintype α] [DecidableEq ι] [Nonempty α]

/-- Delsarte's LP bound. The coefficients may lie in any ordered field. -/
theorem delsarte {C : Finset (ι → α)} {d : ℕ} (sep : Separated C d)
    (a : ℕ → R) (ha : ∀ k, k ≤ Fintype.card ι → 0 ≤ a k)
    (hf : ∀ j, 0 < j → d ≤ j → j ≤ Fintype.card ι →
      expansion (Fintype.card ι) (Fintype.card α) a j ≤ 0) :
    (C.card : R) * a 0 ≤ expansion (Fintype.card ι) (Fintype.card α) a 0 := by
  rcases C.eq_empty_or_nonempty with rfl | hc
  · rw [card_empty, Nat.cast_zero, zero_mul]
    refine sum_nonneg fun k hk => mul_nonneg (ha k (Nat.le_of_lt_succ (mem_range.mp hk))) ?_
    rw [kraw_diagonal]
    have h : (1 : ℤ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
    exact Int.cast_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr h) _))
  have hi (k) (hk : k ∈ range (Fintype.card ι + 1)) :
      0 ≤ a k * (dualMass C k : R) :=
    mul_nonneg (ha k (Nat.le_of_lt_succ (mem_range.mp hk)))
      (Int.cast_nonneg (dualMass_nonneg C k))
  have h := single_le_sum hi (mem_range.mpr (Nat.zero_lt_succ (Fintype.card ι)))
  rw [dualMass_zero, Int.cast_pow, Int.cast_natCast, ← total_expansion] at h
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hc) : (0 : R) < C.card)
  calc
    _ = a 0 * (C.card : R) ^ 2 := by ring
    _ ≤ _ := h.trans (diagonal_majorant sep _ hf)

theorem delsarte_ratio {C : Finset (ι → α)} {d : ℕ} (sep : Separated C d)
    (a : ℕ → R) (a0 : 0 < a 0) (ha : ∀ k, k ≤ Fintype.card ι → 0 ≤ a k)
    (hf : ∀ j, 0 < j → d ≤ j → j ≤ Fintype.card ι →
      expansion (Fintype.card ι) (Fintype.card α) a j ≤ 0) :
    (C.card : R) ≤ expansion (Fintype.card ι) (Fintype.card α) a 0 / a 0 :=
  (le_div_iff₀ a0).mpr (delsarte sep a ha hf)

end Certificates

section Linear
open Polynomial
variable [DecidableEq ι] {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem linearTransform (D : Submodule K (ι → K)) (k : ℕ) :
    (∑ x ∈ words D, Kraw (Fintype.card ι) (Fintype.card K) k (hammingNorm x)) =
      ((words D).card : ℤ) *
        ((words (dual D)).filter fun y => hammingNorm y = k).card := by
  have h := congrArg (fun p : ℤ[X] => p.coeff k) (macWilliams D (1 : ℤ[X]) X)
  have g : ((words D).card : ℤ[X]) = C ((words D).card : ℤ) := (map_natCast ..).symm
  change (_ * _ : ℤ[X]).coeff k = (_ : ℤ[X]).coeff k at h
  rw [g, coeff_C_mul] at h
  simp only [enumerator, finsetSum_coeff, one_pow, one_mul, coeff_X_pow,
    eq_comm (a := k), sum_boole] at h
  rw [h]
  refine sum_congr rfl fun x _ => ?_
  rw [Kraw, mul_comm ((1 - X) ^ _), map_sub, map_natCast, map_one]

theorem dualDistribution_linear (D : Submodule K (ι → K)) (k : ℕ) :
    dualDistribution (words D) k = ((words D).card : ℚ) *
      ((words (dual D)).filter fun y => hammingNorm y = k).card := by
  have h (y) (hy : y ∈ words D) :
      (∑ x ∈ words D, Kraw (Fintype.card ι) (Fintype.card K) k (hammingDist y x)) =
        ((words D).card : ℤ) *
          ((words (dual D)).filter fun z => hammingNorm z = k).card := by
    rw [← linearTransform]
    refine sum_nbij' (fun x => -y + x) (fun x => y + x) ?_ ?_ (fun _ _ => by abel)
      (fun _ _ => by abel) (fun _ _ => by rw [hammingDist_eq_hammingNorm])
    · exact fun x hx => mem_words.mpr (D.add_mem (D.neg_mem (mem_words.mp hy)) (mem_words.mp hx))
    · exact fun x hx => mem_words.mpr (D.add_mem (mem_words.mp hy) (mem_words.mp hx))
  have hp : (0 : ℚ) < (words D).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨0, mem_words.mpr D.zero_mem⟩)
  unfold dualDistribution dualMass
  rw [sum_eq_card_nsmul h, nsmul_eq_mul, div_eq_iff hp.ne']
  push_cast
  ring

end Linear

end SymmetricTableauxAndCodingBounds.Coding
