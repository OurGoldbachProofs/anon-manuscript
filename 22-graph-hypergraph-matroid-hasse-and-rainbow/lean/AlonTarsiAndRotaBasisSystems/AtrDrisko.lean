import AlonTarsiAndRotaBasisSystems.AtrDriskoPair
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.NumberTheory.Wilson

/-!
# Drisko's prime-plus-one orders

Pinning the first image in a derangement removes one further factor of
the prime over the integers. In the resulting sum, all residual boards
have degree `p - 1` and the same unit residue. The signed sum of the
pinned derangements is calculated by a rank-one determinant identity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Drisko

noncomputable section

variable {m : ℕ}

/-- Pin the image of zero to the element one. -/
def pin (f : Equiv.Perm (Fin (m + 2)) → ℤ) : ℤ :=
  ∑ σ, if σ 0 = 1 then f σ else 0

/-- All off-diagonal choices give the same sum. -/
theorem pin_sum (f : Equiv.Perm (Fin (m + 2)) → ℤ)
    (hc : ∀ (r σ : Equiv.Perm (Fin (m + 2))), f σ = f (r.permCongr σ))
    (hz : ∀ σ, σ 0 = 0 → f σ = 0) :
    (∑ σ, f σ) = (m + 1 : ℕ) * pin f := by
  have hw (a : Fin (m + 2)) (ha : a ≠ 0) :
      (∑ σ : Equiv.Perm (Fin (m + 2)), if σ 0 = a then f σ else 0) = pin f := by
    let r := Equiv.swap a (1 : Fin (m + 2))
    have hr : r 0 = 0 := Equiv.swap_apply_of_ne_of_ne ha.symm zero_ne_one
    have h1 : r a = 1 := Equiv.swap_apply_left _ _
    refine Fintype.sum_equiv r.permCongr _ _ fun σ => ?_
    have he : r.permCongr σ 0 = 1 ↔ σ 0 = a := by
      rw [Equiv.permCongr_apply, r.symm_apply_eq.mpr hr.symm, ← h1, r.injective.eq_iff]
    rw [hc r σ]
    simp only [he]
  have he : (∑ σ, f σ) =
      ∑ a ∈ Finset.univ.erase (0 : Fin (m + 2)),
        ∑ σ : Equiv.Perm (Fin (m + 2)), if σ 0 = a then f σ else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_ite_eq]
    by_cases h : σ 0 = 0
    · simp [h, hz σ h]
    · simp [h]
  rw [he, Finset.sum_congr rfl (g := fun _ => pin f) (fun a ha => hw a (Finset.mem_erase.mp ha).1),
    Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  rfl

def derSign (σ : Equiv.Perm (Fin (m + 2))) : ℤ :=
  if ∀ i, σ i ≠ i then (Equiv.Perm.sign σ : ℤ) else 0

theorem derSign_conjugate (r σ : Equiv.Perm (Fin (m + 2))) :
    derSign σ = derSign (r.permCongr σ) := by
  have he : (∀ i, σ i ≠ i) ↔ (∀ i, r.permCongr σ i ≠ i) := by
    refine r.forall_congr fun i => ?_
    simp
  simp only [derSign, he, Equiv.Perm.sign_permCongr]

theorem derSign_sum (hm : Even m) :
    (∑ σ : Equiv.Perm (Fin (m + 2)), derSign σ) = -((m + 1 : ℕ) : ℤ) := by
  let A : Matrix (Fin (m + 2)) Unit ℤ := Matrix.of fun _ _ => 1
  let B : Matrix Unit (Fin (m + 2)) ℤ := Matrix.of fun _ _ => 1
  have hd : (1 - A * B).det = -((m + 1 : ℕ) : ℤ) := by
    rw [Matrix.det_one_sub_mul_comm, Matrix.det_unique]
    simp [Matrix.mul_apply, A, B]
    lia
  rw [← hd, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hu (i : Fin (m + 2)) :
      (1 - A * B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) (σ i) i = if σ i ≠ i then (-1 : ℤ) else 0 := by
    by_cases h : σ i = i <;> simp [Matrix.mul_apply, A, B, h]
  simp_rw [hu]
  rw [Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    (hm.add (show Even 2 from ⟨1, rfl⟩)).neg_one_pow, Int.cast_id, derSign]
  split <;> simp

theorem derSign_pin (hm : Even m) :
    pin (derSign (m := m)) = -1 := by
  have h0 (σ : Equiv.Perm (Fin (m + 2))) (h : σ 0 = 0) : derSign σ = 0 :=
    ite_eq_right (fun hσ => hσ 0 h)
  have h := pin_sum _ derSign_conjugate h0
  rw [derSign_sum hm] at h
  apply mul_left_cancel₀ (show ((m + 1 : ℕ) : ℤ) ≠ 0 from Nat.cast_ne_zero.mpr m.succ_ne_zero)
  rw [← h, mul_neg, mul_one]

/-- The integer after fixing the first symbol and the first position of the second. -/
def pinned (m : ℕ) : ℤ :=
  pin (fun σ : Equiv.Perm (Fin (m + 2)) => pair m 1 σ)

theorem pinned_factor (hm : Even m) :
    Atr.Glynn.coefficient (m + 2) =
      (m + 2).factorial * (((m + 1 : ℕ) : ℤ) * pinned m) := by
  rw [normalize hm, pinned, pin_sum _ (pair_conjugate hm) (fun _ h => pair_collision 0 h)]

variable {K : Type*} [Field K] [Fintype K]

/-- Every derangement leaves a regular board of degree `m`. -/
theorem pair_residue (h : m + 1 = Fintype.card K) (σ : Equiv.Perm (Fin (m + 2))) :
    (pair m 1 σ : K) = (derSign σ : K) * (m.factorial : K) ^ (m + 2) := by
  by_cases hs : ∀ i, σ i ≠ i
  · have hr (i : Fin (m + 2)) : (holes 1 σ i).card = m := remaining_card (hs i)
    have hc (j : Fin (m + 2)) : (col (holes 1 σ) j).card = m := by
      rw [transpose_holes]
      refine remaining_card ?_
      change σ.symm j ≠ j
      exact fun he => hs j (by rw [← he, σ.apply_symm_apply, he])
    rw [pair, derSign, ite_eq_left hs, Equiv.Perm.sign_one, Units.val_one, one_mul,
      Int.cast_mul, regular_residue h _ hr hc]
  · obtain ⟨i, hi⟩ := not_forall.mp hs
    rw [pair_collision i (not_not.mp hi), derSign, ite_eq_right hs, Int.cast_zero, zero_mul]

theorem pinned_residue (hm : Even m) (h : m + 1 = Fintype.card K) :
    (pinned m : K) = -((m.factorial : K) ^ (m + 2)) := by
  have hs : (pinned m : K) =
      (pin (derSign (m := m)) : K) * (m.factorial : K) ^ (m + 2) := by
    rw [pinned, pin, pin, Int.cast_sum, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases he : σ 0 = 1
    · rw [ite_eq_left he, ite_eq_left he, pair_residue h]
    · rw [ite_eq_right he, ite_eq_right he, Int.cast_zero, zero_mul]
  rw [hs, derSign_pin hm, Int.cast_neg, Int.cast_one, neg_one_mul]

theorem prime_residue {p : ℕ} [Fact (Nat.Prime p)] (hm : Even m) (h : m + 1 = p) :
    (pinned m : ZMod p) = -1 := by
  have hf : (m.factorial : ZMod p) = -1 := by
    have hs : p - 1 = m := by rw [← h, Nat.add_sub_cancel]
    simpa only [hs] using ZMod.wilsons_lemma p
  rw [pinned_residue hm (h.trans (ZMod.card p).symm), hf,
    (hm.add (show Even 2 from ⟨1, rfl⟩)).neg_one_pow]

/-- Drisko's theorem, with an explicit integer witness for the divided residue. -/
theorem prime_nonzero {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) :
    Atr.Glynn.coefficient (p + 1) ≠ 0 := by
  obtain ⟨a, ha⟩ := ho
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hm : Even (2 * a) := ⟨a, two_mul a⟩
  have hz : pinned (2 * a) ≠ 0 := by
    intro he
    have hr := prime_residue hm ha.symm
    rw [he, Int.cast_zero] at hr
    exact neg_ne_zero.mpr one_ne_zero hr.symm
  rw [ha, pinned_factor hm]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hz)

/-- Even after removing both orbit factors, proper extension fields give zero. -/
theorem extension_zero {p : ℕ} [CharP K p] (hp : Nat.Prime p) (hm : Even m)
    (h : m + 1 = Fintype.card K) (he : p < Fintype.card K) :
    (pinned m : K) = 0 := by
  have hpm : p ≤ m := Nat.lt_succ_iff.mp (he.trans_eq h.symm)
  have hf : (m.factorial : K) = 0 :=
    (CharP.cast_eq_zero_iff K p _).mpr (hp.dvd_factorial.mpr hpm)
  rw [pinned_residue hm h, hf, zero_pow (Nat.succ_ne_zero _), neg_zero]

end

end Atr.Drisko
