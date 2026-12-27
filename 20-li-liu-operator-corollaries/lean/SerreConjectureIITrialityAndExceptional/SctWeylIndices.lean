import SerreConjectureIITrialityAndExceptional.SctOrbitRoutes
import SerreConjectureIITrialityAndExceptional.SctAffineDeletion
import SerreConjectureIITrialityAndExceptional.SctFrameD8
import SerreConjectureIITrialityAndExceptional.SctFrameA8
import SerreConjectureIITrialityAndExceptional.SctFrameA7A1
import SerreConjectureIITrialityAndExceptional.SctFrameA5A2A1
import SerreConjectureIITrialityAndExceptional.SctFrameA4A4
import SerreConjectureIITrialityAndExceptional.SctFrameD5A3
import SerreConjectureIITrialityAndExceptional.SctFrameE6A2
import SerreConjectureIITrialityAndExceptional.SctFrameE7A1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

def family : Fin 8 → Frame :=
  ![frameD8,frameA8,frameA7A1,frameA5A2A1,frameA4A4,frameD5A3,frameE6A2,frameE7A1]

def indices : Fin 8 → ℕ := ![135,1920,8640,80640,48384,15120,2240,120]

def component (j : Fin 8) := regularGroup (family j).w (family j).m

theorem filterTest : ∀ j : Fin 8, roots.all (fun x =>
    decide ((family j).m ∣ dot x (family j).w) == member j x) = true := by decide +kernel

theorem deleted (j : Fin 8) :
    component j = Subgroup.closure {g | ∃ x : Root, x.val ∈ subsystem j ∧ mirror x = g} := by
  unfold component regularGroup
  congr 1
  ext g
  have h (x : Root) : (family j).m ∣ dot x.val (family j).w ↔ x.val ∈ subsystem j := by
    have m := (membership _).mpr x.property
    have e := beq_iff_eq.mp (List.all_eq_true.mp (filterTest j) x.val m)
    simp only [subsystem,List.mem_filter,m,true_and,← e,decide_eq_true_eq]
  simp only [Set.mem_ofPred_eq,h]

theorem sizesProduct (j : Fin 8) : indices j * Nat.card (component j) = 696729600 := by
  fin_cases j
  · change 135 * Nat.card (regularGroup frameD8.w frameD8.m) = _
    rw [orderD8]
  · change 1920 * Nat.card (regularGroup frameA8.w frameA8.m) = _
    rw [orderA8]
  · change 8640 * Nat.card (regularGroup frameA7A1.w frameA7A1.m) = _
    rw [orderA7A1]
  · change 80640 * Nat.card (regularGroup frameA5A2A1.w frameA5A2A1.m) = _
    rw [orderA5A2A1]
  · change 48384 * Nat.card (regularGroup frameA4A4.w frameA4A4.m) = _
    rw [orderA4A4]
  · change 15120 * Nat.card (regularGroup frameD5A3.w frameD5A3.m) = _
    rw [orderD5A3]
  · change 2240 * Nat.card (regularGroup frameE6A2.w frameE6A2.m) = _
    rw [orderE6A2]
  · change 120 * Nat.card (regularGroup frameE7A1.w frameE7A1.m) = _
    rw [orderE7A1]

theorem index (j : Fin 8) : (component j).relIndex weyl = indices j := by
  have le : component j ≤ weyl := regular_le _ _
  have h := Subgroup.relIndex_mul_card (component j) weyl
  rw [inf_eq_left.mpr le, order] at h
  have n : Nat.card (component j) ≠ 0 := by
    intro e
    rw [e,mul_zero] at h
    contradiction
  exact mul_right_cancel₀ n (h.trans (sizesProduct j).symm)

theorem primeFactorization : Nat.card weyl = 2^14 * 3^5 * 5^2 * 7 := by
  rw [order]
  decide

end SerreConjectureIITrialityAndExceptional.E8
