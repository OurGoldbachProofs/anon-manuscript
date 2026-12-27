import SerreConjectureIITrialityAndExceptional.SctHahnWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Twisted

open HahnSeries


abbrev Word := Slot × Slot × Slot

def total (u : Word) := degree u.1 + degree u.2.1 + degree u.2.2

noncomputable def term (x : Model) (u : Word) : FieldOfSeries :=
  let t := total u
  let c := tensor (basis u.1) (basis u.2.1) (basis u.2.2)
  if triple (third t) = t then
    single (third t) c * (x u.1 * x u.2.1 * x u.2.2)
  else 0

noncomputable def norm (x : Model) := ∑ u, term x u

theorem leading (x : Model) (i : Slot) (hi : x i ≠ 0) :
    term x (i,i,i) ≠ 0 ∧ (term x (i,i,i)).order = wt x i := by
  have h : third (total (i,i,i)) = degree i := cancel _
  simp only [term,h,diag,show triple (degree i) = total (i,i,i) by rfl,↓reduceIte]
  have e := mul_ne_zero hi hi
  exact ⟨mul_ne_zero (single_ne_zero one_ne_zero) (mul_ne_zero e hi), by
    rw [order_mul (single_ne_zero one_ne_zero) (mul_ne_zero e hi),order_single one_ne_zero,
      order_mul e hi,order_mul hi hi]; rfl⟩

theorem termWeight (x : Model) (u : Word) (h : term x u ≠ 0) :
    x u.1 ≠ 0 ∧ x u.2.1 ≠ 0 ∧ x u.2.2 ≠ 0 ∧
    triple (term x u).order = wt x u.1 + wt x u.2.1 + wt x u.2.2 := by
  unfold term at *
  dsimp only at *
  split at h
  next e =>
    simp only [e, ↓reduceIte]
    have p := left_ne_zero_of_mul h
    have q := right_ne_zero_of_mul h
    have r := left_ne_zero_of_mul q
    have l := right_ne_zero_of_mul q
    have a := left_ne_zero_of_mul r
    have b := right_ne_zero_of_mul r
    refine ⟨a,b,l,?_⟩
    rw [order_mul p q,order_single (fun z => p (by rw [z,single_eq_zero])),order_mul r l,order_mul a b]
    have d (s t : Gamma) : triple (s+t) = triple s + triple t := by unfold triple; abel
    rw [d,e]
    unfold total wt triple
    abel
  next => contradiction

end SerreConjectureIITrialityAndExceptional.Twisted
