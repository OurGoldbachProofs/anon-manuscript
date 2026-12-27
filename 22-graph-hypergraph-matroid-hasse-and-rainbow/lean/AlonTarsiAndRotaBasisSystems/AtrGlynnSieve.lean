import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Boolean extraction for the determinant power

A mask has a weight of −1 for each missing coordinate. The product of
the coordinate weights extracts exactly those degree-`n` monomials in
`n` coordinates for which every variable occurs once.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Glynn

noncomputable section

/-- The signed coefficient indexed by the positions of each symbol. -/
def coefficient (n : ℕ) : ℤ := by
  classical
  exact ∑ σ : Fin n → Equiv.Perm (Fin n),
    if ∀ i, Function.Bijective (fun j => σ j i) then
      ∏ j, (Equiv.Perm.sign (σ j) : ℤ) else 0

variable {n : ℕ} {R : Type*} [CommRing R]

def bit (R : Type*) [CommRing R] (b : Bool) : R := if b then 1 else 0

def weight (R : Type*) [CommRing R] (s : Fin n → Bool) : R :=
  ∏ i, if s i then 1 else -1

/-- A single mask imposes surjectivity. Each unoccupied fiber contributes zero. -/
theorem mask (f : Fin n → Fin n) [Decidable (Function.Bijective f)] :
    (∑ s : Fin n → Bool, weight R s * ∏ i, bit R (s (f i))) =
      if Function.Bijective f then (1 : R) else 0 := by
  have hf (s : Fin n → Bool) :
      (∏ i, bit R (s (f i))) =
      ∏ j, ∏ _i ∈ Finset.univ.filter (fun i => f i = j), bit R (s j) := by
    rw [← Finset.prod_fiberwise Finset.univ f (fun i => bit R (s (f i)))]
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  let W (j : Fin n) (b : Bool) : R :=
    (if b then 1 else -1) * ∏ _i ∈ Finset.univ.filter (fun i => f i = j), bit R b
  simp_rw [hf, weight, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) W]
  by_cases h : Function.Bijective f
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun j _ => ?_
    obtain ⟨i, hi⟩ := h.2 j
    have hz : (∏ _k ∈ Finset.univ.filter (fun k => f k = j), bit R false) = 0 :=
      Finset.prod_eq_zero (i := i) (by simp [hi]) rfl
    rw [Fintype.sum_bool]
    simp only [W, hz]
    simp [ show bit R true = 1 from rfl]
  · rw [ite_eq_right h]
    have hm : ¬Function.Surjective f := mt Finite.surjective_iff_bijective.mp h
    obtain ⟨j, hj⟩ := not_forall.mp hm
    have hem : (Finset.univ.filter (fun k => f k = j)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun k hk => hj ⟨k, (Finset.mem_filter.mp hk).2⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [Fintype.sum_bool]
    simp [W, hem]

/-- Applying the mask to one linear form counts all orderings of the variables. -/
theorem mask_power (y : Fin n → R) :
    (∑ s : Fin n → Bool, weight R s * (∑ i, bit R (s i) * y i) ^ n) =
      n.factorial * ∏ i, y i := by
  classical
  simp_rw [Fintype.sum_pow, Finset.mul_sum, Finset.prod_mul_distrib, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, mask]
  have hc : (n.factorial : R) * ∏ i, y i = ∑ _σ : Equiv.Perm (Fin n), ∏ i, y i := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hc]
  symm
  refine Fintype.sum_of_injective (fun σ : Equiv.Perm (Fin n) => ⇑σ)
    (fun _ _ h => Equiv.ext (congrFun h)) _ _ ?_ ?_
  · intro f hf
    have hn : ¬Function.Bijective f := fun h => hf ⟨Equiv.ofBijective f h, rfl⟩
    rw [ite_eq_right hn, zero_mul]
  · intro σ
    rw [ite_eq_left σ.bijective, one_mul, Equiv.prod_comp]

/-- A Boolean matrix, stored by rows. -/
def board (R : Type*) [CommRing R] (b : Fin n → Fin n → Bool) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => bit R (b i j)

/-- Expand along the rows so that each row mask acts on its own indices. -/
theorem board_expansion (b : Fin n → Fin n → Bool) :
    (board R b).det ^ n = ∑ σ : Fin n → Equiv.Perm (Fin n),
      (∏ j, ((Equiv.Perm.sign (σ j) : ℤ) : R)) *
      ∏ i, ∏ j, bit R (b i (σ j i)) := by
  rw [← Matrix.det_transpose, Matrix.det_apply', Fintype.sum_pow]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_comm (f := fun j i =>
    (board R b).transpose (σ j i) i)]
  rfl

/-- All rows must be permutations, independently of the characteristic. -/
theorem mask_board (σ : Fin n → Equiv.Perm (Fin n))
    [Decidable (∀ i, Function.Bijective (fun j => σ j i))] :
    (∑ b : Fin n → Fin n → Bool, (∏ i, weight R (b i)) *
      ∏ i, ∏ j, bit R (b i (σ j i))) =
      if ∀ i, Function.Bijective (fun j => σ j i) then (1 : R) else 0 := by
  classical
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Fin n → Bool)
    (fun i s => weight R s * ∏ j, bit R (s (σ j i)))]
  simp_rw [mask]
  by_cases h : ∀ i, Function.Bijective (fun j => σ j i)
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one (fun i _ => ite_eq_left (h i))
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Inclusion-exclusion formula over every commutative ring. -/
theorem mask_det (n : ℕ) :
    (∑ b : Fin n → Fin n → Bool, (∏ i, weight R (b i)) * (board R b).det ^ n) =
      (coefficient n : R) := by
  classical
  simp_rw [board_expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold coefficient
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [mul_left_comm _ (∏ j, ((Equiv.Perm.sign (σ j) : ℤ) : R))]
  rw [← Finset.mul_sum, mask_board]
  split <;> simp

end

end Atr.Glynn
