import BostonMarkinMinimalRamificationLifting.BmrResponse
import BostonMarkinMinimalRamificationLifting.BmrLinearSolve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open scoped commutatorElement

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

theorem coordinate_sum (v : I → ZMod p) :
    (∑ i, (v i).val • (Pi.single i 1 : I → ZMod p)) = v := by
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [nsmul_eq_mul]
  · intro i _ h
    simp [Pi.single_eq_of_ne (Ne.symm h)]
  · simp

theorem from_columns {d : (I → ZMod p) → G} {t : G} (h : gradedAction t d)
    (A : Matrix I I (ZMod p)) (z : (I → ZMod p) → G) (hz : ∀ a b, z (a+b) = z a * z b)
    (cols : ∀ i : I, ⁅d (Pi.single i 1),t⁆ = z (A.mulVec (Pi.single i 1))) (v : I → ZMod p) :
    ⁅d v,t⁆ = z (A.mulVec v) := by
  let P : (I → ZMod p) → Prop := fun w => ⁅d w,t⁆ = z (A.mulVec w)
  have hz₀ : z 0 = 1 := by
    have hh := hz 0 0
    rw [add_zero] at hh
    exact mul_left_cancel (hh.symm.trans (mul_one _).symm)
  have base : P 0 := by simp [P,action_zero h,hz₀]
  have step (a b) (ha : P a) (hb : P b) : P (a+b) := by
    unfold P at *
    rw [action_add h, Matrix.mulVec_add, hz, ha, hb]
  have term (i : I) (n : ℕ) : P (n • Pi.single i 1) := by
    induction n with
    | zero => simpa using base
    | succ n ih => rw [succ_nsmul]; exact step _ _ ih (cols i)
  have sum (S : Finset I) : P (∑ i ∈ S, (v i).val • Pi.single i 1) := by
    induction S using Finset.induction_on with
    | empty => simpa using base
    | @insert i S hi ih => rw [Finset.sum_insert hi]; exact step _ _ (term _ _) ih
  exact (coordinate_sum v) ▸ sum Finset.univ

end BostonMarkinMinimalRamificationLifting

end
