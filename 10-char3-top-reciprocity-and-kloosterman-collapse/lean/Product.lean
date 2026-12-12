import Kloosterman

namespace Top3

open Finset

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]

/-- Changing variables y = d z preserves the character weight when d is a unit. -/
theorem scaledBessel (ψ : AddChar E ℂ) (hψ : ψ ≠ 1) (h2 : (2 : E) ≠ 0)
    (a d : E) (hd : d ≠ 0) :
    (∑ y : E, (quadraticChar E (y ^ 2 - d ^ 2) : ℂ) * ψ (a * y)) =
      klFactor ψ (a * d) := by
  rw [← besselKloosterman ψ hψ h2]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft₀ d hd)
  intro z
  change _ = (quadraticChar E ((d * z) ^ 2 - d ^ 2) : ℂ) * ψ (a * (d * z))
  rw [show (d * z) ^ 2 - d ^ 2 = d ^ 2 * (z ^ 2 - 1) by ring,
    map_mul (quadraticChar E), quadraticChar_sq_one' hd, one_mul, mul_assoc]

/-- If the shift vanishes in a component, the weight excludes just the origin. -/
theorem zeroShift (ψ : AddChar E ℂ) (hψ : ψ ≠ 1) (a : E) :
    (∑ y : E, (quadraticChar E (y ^ 2) : ℂ) * ψ (a * y)) =
      (if a = 0 then (Fintype.card E : ℂ) else 0) - 1 := by
  rw [← fieldOrthogonality ψ hψ, ← sum_erase_add univ _ (mem_univ (0 : E)),
    ← sum_erase_add univ (fun z => ψ (a * z)) (mem_univ (0 : E))]
  simp only [zero_pow (by decide : 2 ≠ 0), quadraticChar_zero, Int.cast_zero, zero_mul,
    mul_zero, AddChar.map_zero_eq_one, add_zero, add_sub_cancel_right]
  apply sum_congr rfl
  intro y hy
  rw [quadraticChar_sq_one' (ne_of_mem_erase hy), Int.cast_one, one_mul]

noncomputable def localFactor (ψ : AddChar E ℂ) (a d : E) : ℂ :=
  if d = 0 then (if a = 0 then (Fintype.card E : ℂ) else 0) - 1
  else klFactor ψ (a * d)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
  [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

/-- Complete transform in CRT coordinates, including degenerate components. -/
theorem productTransform (ψ : ∀ i, AddChar (F i) ℂ) (hψ : ∀ i, ψ i ≠ 1)
    (h2 : ∀ i, (2 : F i) ≠ 0) (a d : ∀ i, F i) :
    (∑ y : ∀ i, F i, (∏ i, (quadraticChar (F i) (y i ^ 2 - d i ^ 2) : ℂ)) *
      ∏ i, ψ i (a i * y i)) = ∏ i, localFactor (ψ i) (a i) (d i) := by
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (x : F i) =>
    (quadraticChar (F i) (x ^ 2 - d i ^ 2) : ℂ) * ψ i (a i * x))]
  apply prod_congr rfl
  intro i _
  unfold localFactor
  split <;> rename_i h
  · simpa [h] using zeroShift (ψ i) (hψ i) (a i)
  · exact scaledBessel (ψ i) (hψ i) (h2 i) (a i) (d i) h

/-- All components are Kloosterman factors when the shift is a unit. -/
theorem productCollapse (ψ : ∀ i, AddChar (F i) ℂ) (hψ : ∀ i, ψ i ≠ 1)
    (h2 : ∀ i, (2 : F i) ≠ 0) (a d : ∀ i, F i) (hd : ∀ i, d i ≠ 0) :
    (∑ y : ∀ i, F i, (∏ i, (quadraticChar (F i) (y i ^ 2 - d i ^ 2) : ℂ)) *
      ∏ i, ψ i (a i * y i)) = ∏ i, klFactor (ψ i) (a i * d i) := by
  simpa [localFactor, hd] using productTransform ψ hψ h2 a d

end Top3
