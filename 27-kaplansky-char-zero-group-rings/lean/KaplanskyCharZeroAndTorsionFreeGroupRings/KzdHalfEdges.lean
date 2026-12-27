import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {D V A : Type*} [Fintype D] [Fintype V] [AddCommMonoid A]

omit [Fintype V] in
theorem edgeBalance (tail : D → V) (flip : D → D) (w : V → A)
    (rev : Function.Involutive flip) (free : ∀ d, flip d ≠ d)
    (opp : ∀ d, w (tail d) + w (tail (flip d)) = 0) :
    ∑ d, w (tail d) = 0 :=
  Finset.sum_involution (fun d _ => flip d) (fun d _ => opp d)
    (fun d _ _ => free d) (fun _ _ => Finset.mem_univ _) (fun d _ => rev d)

theorem degreeBalance [DecidableEq V] (tail : D → V) (flip : D → D) (w : V → A)
    (rev : Function.Involutive flip) (free : ∀ d, flip d ≠ d)
    (opp : ∀ d, w (tail d) + w (tail (flip d)) = 0) :
    ∑ v, (Finset.univ.filter (fun d => tail d = v)).card • w v = 0 := by
  have e := edgeBalance tail flip w rev free opp
  rw [← Finset.sum_fiberwise Finset.univ tail (fun d => w (tail d))] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro v _
  rw [← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi => congrArg w (Finset.mem_filter.mp hi).2.symm

theorem oddCancellation [DecidableEq V] (tail : D → V) (flip : D → D) (w : V → A)
    (rev : Function.Involutive flip) (free : ∀ d, flip d ≠ d)
    (opp : ∀ d, w (tail d) + w (tail (flip d)) = 0)
    (deg : ∀ v, (Finset.univ.filter (fun d => tail d = v)).card • w v = w v) :
    ∑ v, w v = 0 := by
  simpa only [deg] using degreeBalance tail flip w rev free opp

theorem signedCarry [DecidableEq V] {A' : Type*} [AddCommGroup A'] {p : ℕ}
    (tail : D → V) (flip : D → D) (w : V → A') (k : V → ℕ)
    (rev : Function.Involutive flip) (free : ∀ d, flip d ≠ d)
    (opp : ∀ d, w (tail d) + w (tail (flip d)) = 0)
    (deg : ∀ v, (Finset.univ.filter (fun d => tail d = v)).card = 1 + p*k v) :
    (∑ v, w v) = -(p • ∑ v, k v • w v) := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [deg, add_smul, one_smul, mul_smul, Finset.sum_add_distrib,
    Finset.sum_nsmul] using degreeBalance tail flip w rev free opp

end KaplanskyCharZeroAndTorsionFreeGroupRings
