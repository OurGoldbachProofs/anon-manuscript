import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace AffineShiftedStrip.Kloosterman
open Finset


section
open Polynomial
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem boundCubeRoots (c : K) (f : ℕ) (hf : Fintype.card K = 2^f) :
    #{x : K | x = 0 ∨ x^3 = c} ≤ 2^(Nat.gcd 2 f) := by
  have h₁ : #{x : K | x = 0 ∨ x^3 = c} ≤ #{x : K | x^3 = c}+1 := by
    refine (card_le_card ?_).trans (card_insert_le 0 ({x : K | x^3 = c} : Finset K))
    intro x hx
    simpa using hx
  refine h₁.trans ?_
  rw [Nat.gcd_rec]
  by_cases h : f%2 = 0
  · have hc : #{x : K | x^3 = c} ≤ 3 := by
      rw [← natDegree_X_pow_sub_C c (n:=3)]
      refine card_le_degree_of_subset_roots ?_
      intro x hx
      rw [mem_roots (X_pow_sub_C_ne_zero (by decide : 0 < 3) c)]
      simp only [IsRoot.def, eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
      simpa only [natDegree_X_pow_sub_C] using (mem_filter.mp hx).2
    rw [h]
    exact Nat.add_le_add_right hc 1
  have he : Fintype.card K % 3 = 2 := by
    rw [hf,show f = 2*(f/2)+1 by omega,pow_succ,pow_mul]
    have hmod : (2^2:ℕ)^(f/2) ≡ 1^(f/2) [MOD 3] :=
      Nat.ModEq.pow _ (by decide)
    rw [one_pow] at hmod
    exact hmod.mul_right 2
  let d := (2 * Fintype.card K - 1) / 3
  have hx (x : K) : x^3 = c → x = c^d := by
    intro hx
    rw [← hx,← pow_mul,show 3*d = Fintype.card K + (Fintype.card K-1) by unfold d; omega,
        pow_add,FiniteField.pow_card]
    by_cases hz : x = 0
    · rw [hz,zero_mul]
    rw [FiniteField.pow_card_sub_one_eq_one x hz,mul_one]
  have h₂ : #{x : K | x^3 = c} ≤ #({c^d} : Finset K) := by
    apply card_le_card
    intro x h'
    exact mem_singleton.mpr (hx x (mem_filter.mp h').2)
  rw [card_singleton] at h₂
  rw [show f%2 = 1 by omega]
  exact Nat.add_le_add_right h₂ 1

end

theorem cubicKernel {K : Type} [Field K] [CharP K 2] (A : K) (hA : A ≠ 0) (z : K) :
    (A*z^2)^2 + A*z = 0 ↔ z = 0 ∨ z^3 = A⁻¹ := by
  rw [show (A*z^2)^2+A*z = A*z*(A*z^3+1) by ring,mul_eq_zero,mul_eq_zero,
    or_iff_right hA,← CharTwo.sub_eq_add,sub_eq_zero,mul_comm A (z^3)]
  exact or_congr_right ⟨fun h => mul_right_cancel₀ hA (h.trans (inv_mul_cancel₀ hA).symm),
    fun h => by rw [h,inv_mul_cancel₀ hA]⟩

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

theorem cubicDifference (ψ χ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (htr : ∀ x : K, ψ (x^2) = ψ x) (A : K) (hA : A ≠ 0) (z : K) :
    (∑ x : K, (ψ (A*(x+z)^3) * χ (x+z)) * starRingEnd ℂ (ψ (A*x^3)*χ x)) =
      (ψ (A*z^3) * χ z) * (if z = 0 ∨ z^3 = A⁻¹ then (Fintype.card K : ℂ) else 0) := by
  let t := (A*z^2)^2+A*z
  have hsum : (∑ x : K, ψ (x^2*t)) =
      if z = 0 ∨ z^3 = A⁻¹ then (Fintype.card K : ℂ) else 0 := by
    have h := Equiv.sum_comp (frobeniusEquiv K 2).toEquiv (fun x => ψ (x*t))
    simp only [AddChar.sum_mulShift t hψ,t,cubicKernel A hA z,Nat.cast_ite,Nat.cast_zero] at h
    exact h
  rw [← hsum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_mul (starRingEnd ℂ),mul_mul_mul_comm,← AddChar.map_neg_eq_conj,← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,show x+z+ -x=z by abel]
  have hh : A*(x+z)^3 + -(A*x^3) = A*z^3 + (x*(A*z^2) + x^2*(A*z)) := by
    rw [pow_succ,CharTwo.add_sq]
    ring
  rw [hh, AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,← htr (x*(A*z^2)),mul_pow,
    ← AddChar.map_add_eq_mul,← mul_add]
  unfold t
  ring

theorem cubicGauss (ψ χ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (htr : ∀ x : K, ψ (x^2) = ψ x) (A : K) (hA : A ≠ 0) (f : ℕ)
    (hf : Fintype.card K = 2^f) :
    ‖∑ x : K, ψ (A*x^3) * χ x‖ ≤ Real.sqrt (Fintype.card K * (2:ℝ)^(Nat.gcd 2 f)) := by
  let v := fun x : K => ψ (A*x^3) * χ x
  have hc : (∑ x, v x) * starRingEnd ℂ (∑ x, v x) =
       ∑ z : K, (ψ (A*z^3)*χ z) * (if z = 0 ∨ z^3 = A⁻¹ then (Fintype.card K : ℂ) else 0) := by
    simp_rw [← cubicDifference ψ χ hψ htr A hA]
    rw [sum_comm,map_sum,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul]
    have h := Equiv.sum_comp (Equiv.addLeft x) v
    exact congrArg (· * starRingEnd ℂ (v x)) h.symm
  have ht := norm_sum_le (fun z : K =>
    (ψ (A*z^3)*χ z) * (if z = 0 ∨ z^3 = A⁻¹ then (Fintype.card K : ℂ) else 0)) (s:=univ)
  rw [← hc,norm_mul,Complex.norm_conj,← pow_two] at ht
  simp only [norm_mul,AddChar.norm_apply,one_mul,apply_ite norm,norm_zero,
    Complex.norm_natCast,← sum_filter,sum_const,nsmul_eq_mul] at ht
  apply Real.le_sqrt_of_sq_le
  refine ht.trans ?_
  rw [mul_comm]
  gcongr
  exact_mod_cast boundCubeRoots (A⁻¹) f hf

end AffineShiftedStrip.Kloosterman
