import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

namespace AffineShiftedStrip.ThreeStep.Weyl
open Finset
open scoped ComplexConjugate
noncomputable section
variable {N m : ℕ} [NeZero N]

abbrev Sample (N m : ℕ) := Fin m → ZMod N

def phase (a x : Sample N m) := ∏ i, ZMod.stdAddChar (a i * x i)

def det (a x : Sample N m) :=
  (Matrix.of fun i j => ZMod.stdAddChar (a i * x j)).det

def powerSum (k : ℕ) (x : Sample N m) := ∑ i, ZMod.stdAddChar (x i) ^ k

theorem orthogonal (a b : Sample N m) :
    (∑ x, phase a x * conj (phase b x)) = if a = b then (N:ℂ)^m else 0 := by
  have e (x : Sample N m) :
      phase a x * conj (phase b x) = ∏ i, ZMod.stdAddChar ((a i-b i)*x i) := by
    unfold phase
    rw [map_prod,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,sub_mul,sub_eq_add_neg]
  simp_rw [e]
  rw [← Fintype.prod_sum (fun i (z : ZMod N) => ZMod.stdAddChar ((a i-b i)*z))]
  split
  next h => simp [h, ZMod.card]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (AddChar.sum_eq_zero_of_ne_one
      (ZMod.isPrimitive_stdAddChar N (sub_ne_zero.mpr hi)))

def sign (σ : Equiv.Perm (Fin m)) : ℂ := ((Equiv.Perm.sign σ : ℤ):ℂ)

theorem sign_norm (σ : Equiv.Perm (Fin m)) : sign σ * conj (sign σ) = 1 := by
  have e : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 :=
    congrArg Units.val (Int.units_mul_self _)
  simp only [sign,map_intCast]
  exact_mod_cast e

theorem expansion (a x : Sample N m) :
    det a x = ∑ σ : Equiv.Perm (Fin m), sign σ * phase (a ∘ σ) x :=
  Matrix.det_apply' _

def total (N m : ℕ) : ℂ := m.factorial * (N:ℂ)^m

theorem overlap (a b : Sample N m)
    (ha : Function.Injective a)
    (sep : a = b ∨ ∃ i, ∀ j, a i ≠ b j) :
    (∑ x, det a x * conj (det b x)) = if a = b then total N m else 0 := by
  simp only [expansion, map_sum, map_mul,sum_mul_sum]
  rw [sum_comm]
  have row (σ : Equiv.Perm (Fin m)) :
      (∑ x : Sample N m, ∑ τ : Equiv.Perm (Fin m),
        sign σ * phase (a ∘ σ) x * (conj (sign τ) * conj (phase (b ∘ τ) x))) =
      if a = b then (N:ℂ)^m else 0 := by
    rw [sum_comm]
    have h (τ : Equiv.Perm (Fin m)) :
        (∑ x : Sample N m, sign σ * phase (a ∘ σ) x *
          (conj (sign τ) * conj (phase (b ∘ τ) x))) =
        (sign σ * conj (sign τ)) * (if a ∘ σ = b ∘ τ then (N:ℂ)^m else 0) := by
      rw [← orthogonal,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp_rw [h]
    rcases sep with rfl | ⟨i,hi⟩
    · rw [sum_eq_single σ]
      · simp [sign_norm]
      · intro τ _ hne
        have hn : a ∘ σ ≠ a ∘ τ := fun q =>
          hne (Equiv.ext fun j => ha (congrFun q j).symm)
        simp [hn]
      · simp
    · have hn : a ≠ b := fun q => hi i (congrFun q i)
      rw [ite_eq_right hn]
      apply sum_eq_zero
      intro τ _
      have hh : a ∘ σ ≠ b ∘ τ := fun q =>
        hi _ (by simpa using congrFun q (σ.symm i))
      simp [hh]
  simp only [row,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  split <;> simp [total]

def base (N m : ℕ) : Sample N m := fun i => i.val
def raised (N k : ℕ) (i : Fin m) : Sample N m :=
  fun j => base N m j + if i = j then (k:ZMod N) else 0

theorem multiply (k : ℕ) (x : Sample N m) :
    powerSum k x * det (base N m) x = ∑ j : Fin m, det (raised N k j) x := by
  have h (σ : Equiv.Perm (Fin m)) (j : Fin m) :
      phase (raised N k (σ j) ∘ σ) x =
      phase (base N m ∘ σ) x * ZMod.stdAddChar (x j)^k := by
    simp only [phase,Function.comp_apply,raised,Equiv.apply_eq_iff_eq,add_mul,
      AddChar.map_add_eq_mul,prod_mul_distrib]
    congr 1
    simp only [ite_mul,zero_mul,apply_ite (ZMod.stdAddChar (N:=N)),AddChar.map_zero_eq_one]
    rw [prod_ite_eq,ite_eq_left (mem_univ _),← nsmul_eq_mul,AddChar.map_nsmul_eq_pow]
  simp only [expansion,mul_sum]
  rw [sum_comm (f := fun j (σ : Equiv.Perm (Fin m)) => sign σ * phase (raised N k j ∘ σ) x)]
  apply sum_congr rfl
  intro σ _
  rw [← Equiv.sum_comp σ (fun j => sign σ * phase (raised N k j ∘ σ) x)]
  simp_rw [h]
  unfold powerSum
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end
end AffineShiftedStrip.ThreeStep.Weyl
