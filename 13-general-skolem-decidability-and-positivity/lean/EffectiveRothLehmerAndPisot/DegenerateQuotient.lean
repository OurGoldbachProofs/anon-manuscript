module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveRothLehmerAndPisot

open Polynomial

def cancelSequence (n : ℕ) : ℤ := 1 + (-1)^n

theorem alternating_zero (k : ℕ) :
    cancelSequence (2*k) = 2 ∧ cancelSequence (2*k+1) = 0 := by
  norm_num [cancelSequence,pow_add,pow_mul]

theorem unbounded_zeros (B : ℕ) : ∃ n > B, cancelSequence n = 0 :=
  ⟨2*B+1, by omega, (alternating_zero B).2⟩

theorem null_divisor (k : ℕ) : cancelSequence (2*k+1) ∣ cancelSequence (2*k+1) ∧
    ¬ ∃! y : ℤ, cancelSequence (2*k+1) * y = cancelSequence (2*k+1) := by
  rw [(alternating_zero k).2]
  refine ⟨dvd_refl _, fun h => zero_ne_one (h.unique (by simp) (by simp))⟩

def quotientDen (n : ℕ) : ℤ := 2^n + (-1)^n

theorem parity_quotient (k : ℕ) :
    quotientDen (2*k) ∣ (2:ℤ)^(2*k)+1 ∧
    ¬ quotientDen (2*k+3) ∣ (2:ℤ)^(2*k+3)+1 := by
  have ha : (-1:ℤ)^(2*k) = 1 := by rw [pow_mul]; norm_num
  have hb : (-1:ℤ)^(2*k+3) = -1 := by rw [pow_add,ha]; norm_num
  rw [quotientDen,quotientDen,ha,hb]
  refine ⟨dvd_refl _, fun h => ?_⟩
  have ht := dvd_sub h (dvd_refl _)
  ring_nf at ht
  have hlow : (2:ℤ)^3 ≤ 2^(2*k+3) := pow_le_pow_right₀ (by decide) (by omega)
  have h2 : (2:ℤ)^(2*k+3) + -1 ∣ 2 := by convert! ht using 1; ring
  linarith [Int.le_of_dvd (by decide) h2]

noncomputable def pole (j : ℕ) : ℂ[X] := C (2*4^j) * X - 1

lemma pole_value (j : ℕ) (z : ℂ) : (pole j).eval z = 2*4^j*z-1 := by
  simp [pole]

lemma shifted_pole (i j : ℕ) :
    (pole j).eval ((2*4^i)⁻¹) = 0 ↔ j = i := by
  rw [pole_value,sub_eq_zero, ← div_eq_mul_inv,
    div_eq_one_iff_eq (by norm_num), mul_right_inj' (by norm_num : (2:ℂ) ≠ 0)]
  constructor
  · intro h
    exact (pow_right_strictMono₀ (by decide : (1:ℕ) < 4)).injective (by exact_mod_cast h)
  · rintro rfl
    rfl

/-- The odd subsequence has no nontrivial homogeneous relation between its shifts. -/
theorem odd_no_relation (s : Finset ℕ) (a : ℕ → ℂ)
    (h : ∀ n : ℕ, ∑ j ∈ s, a j * ((2*4^(j+n)+1) / (2*4^(j+n)-1)) = 0) :
    ∀ j ∈ s, a j = 0 := by
  let Q : ℂ[X] := ∑ j ∈ s, C (a j) * (pole j + C 2) * ∏ i ∈ s.erase j, pole i
  have ev (z : ℂ) : Q.eval z = ∑ j ∈ s,
      a j * ((pole j).eval z + 2) * ∏ i ∈ s.erase j, (pole i).eval z := by
    simp only [Q,eval_finsetSum,eval_C,eval_mul,eval_add,eval_prod]
  have hzero : Q = 0 := by
    apply Q.eq_zero_of_infinite_isRoot
    have inj : Function.Injective fun n : ℕ => (4:ℂ)^n := by
      intro i j he
      change (4:ℂ)^i = 4^j at he
      exact (pow_right_strictMono₀ (by decide : (1:ℕ) < 4)).injective (by exact_mod_cast he)
    refine (Set.infinite_range_of_injective inj).mono ?_
    rintro _ ⟨n,rfl⟩
    change Q.eval (4^n) = 0
    rw [ev]
    convert! congrArg (fun t : ℂ => t * ∏ i ∈ s, (pole i).eval (4^n)) (h n) using 1
    · simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.mul_prod_erase s (fun i => (pole i).eval (4^n)) hj, ← mul_assoc]
      have he : (pole j).eval (4^n) = 2 * 4^(j+n) - 1 := by rw [pole_value,pow_add,mul_assoc]
      have hn : (2:ℂ)*4^(j+n)-1 ≠ 0 := by
        rw [sub_ne_zero]
        have : 1 < (2:ℕ)*4^(j+n) := by have := Nat.one_le_pow (j+n) 4 (by decide); omega
        exact_mod_cast this.ne'
      rw [he]
      field_simp
      ring
    · simp
  intro j hj
  have eq := ev ((2*4^j)⁻¹)
  rw [hzero,eval_zero,Finset.sum_eq_single_of_mem j hj] at eq
  · have hn : (∏ i ∈ s.erase j, (pole i).eval ((2*4^j)⁻¹)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi he =>
        (Finset.mem_erase.mp hi).1 ((shifted_pole j i).mp he)
    rw [(shifted_pole j j).mpr rfl, zero_add] at eq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_right hn)).resolve_right (by norm_num)
  · intro b _ hb
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hb.symm,hj⟩)
      ((shifted_pole j j).mpr rfl), mul_zero]

#print axioms alternating_zero
#print axioms unbounded_zeros
#print axioms null_divisor
#print axioms parity_quotient
#print axioms pole_value
#print axioms shifted_pole
#print axioms odd_no_relation

end EffectiveRothLehmerAndPisot
