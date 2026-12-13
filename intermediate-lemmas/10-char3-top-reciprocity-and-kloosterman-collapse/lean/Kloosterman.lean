import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.LinearCombination

namespace Top3

noncomputable section

open Finset

variable {F : Type*} [Field F]

def midpoint (t : Fˣ) : F := ((t : F) + ↑(t⁻¹)) / 2

variable [Fintype F] [DecidableEq F]

/-- On the fiber over z, the two inverse coordinates are z + x and z - x. -/
theorem midpointCount (h2 : (2 : F) ≠ 0) (z : F) :
    ((univ.filter fun t : Fˣ => midpoint t = z).card : ℂ) =
      (quadraticChar F (z ^ 2 - 1) : ℂ) + 1 := by
  have hc : ringChar F ≠ 2 := by
    intro h
    have e := CharP.cast_eq_zero F (ringChar F)
    rw [h, Nat.cast_ofNat] at e
    exact h2 e
  have count : (univ.filter fun t : Fˣ => midpoint t = z).card =
      {x : F | x ^ 2 = z ^ 2 - 1}.toFinset.card := by
    refine card_bij' (fun t _ => (t : F) - z)
      (fun x hx => Units.mkOfMulEqOne (z + x) (z - x) (by
        simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hx
        linear_combination -hx)) ?_ ?_ ?_ ?_
    · intro t ht
      have e := (div_eq_iff h2).mp (mem_filter.mp ht).2
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
      have he : (t : F) * ↑(t⁻¹) = 1 := t.val_inv
      linear_combination (t : F) * e - he
    · intro x _
      refine mem_filter.mpr ⟨mem_univ _, (div_eq_iff h2).mpr ?_⟩
      change z + x + (z - x) = z * 2
      ring
    · intro t _
      apply Units.ext
      change z + ((t : F) - z) = t
      ring
    · intro x _
      change z + x - z = x
      ring
  rw [count]
  exact_mod_cast quadraticChar_card_sqrts hc (z ^ 2 - 1)

def kl (ψ : AddChar F ℂ) (a b : F) : ℂ :=
  ∑ t : Fˣ, ψ (a * (t : F) + b * ↑(t⁻¹))

def klFactor (ψ : AddChar F ℂ) (a : F) : ℂ :=
  kl ψ (a / 2) (a / 2) - if a = 0 then (Fintype.card F : ℂ) else 0

theorem fieldOrthogonality (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a : F) :
    ∑ z : F, ψ (a * z) = if a = 0 then (Fintype.card F : ℂ) else 0 := by
  by_cases ha : a = 0
  · simp [ha]
  rw [ite_eq_right ha, ← AddChar.sum_eq_zero_of_ne_one hψ]
  exact Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ fun _ => rfl

theorem besselKloosterman (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (h2 : (2 : F) ≠ 0) (a : F) :
    (∑ z : F, (quadraticChar F (z ^ 2 - 1) : ℂ) * ψ (a * z)) = klFactor ψ a := by
  unfold klFactor kl
  rw [eq_sub_iff_add_eq, ← fieldOrthogonality ψ hψ a, ← sum_add_distrib]
  refine Eq.trans ?_ ((sum_fiberwise' univ midpoint (fun z => ψ (a * z))).trans ?_)
  · apply sum_congr rfl
    intro z _
    rw [sum_const, nsmul_eq_mul, midpointCount h2, add_mul, one_mul]
  · apply sum_congr rfl
    intro t _
    dsimp [midpoint]
    congr 1
    ring

theorem klFactorThree [CharP F 3] (ψ : AddChar F ℂ) (a : F) :
    klFactor ψ a = kl ψ (-a) (-a) - if a = 0 then (Fintype.card F : ℂ) else 0 := by
  have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  have h : (2 : F) = -1 := by linear_combination h3
  simp [klFactor, h, div_neg]

end

end Top3
