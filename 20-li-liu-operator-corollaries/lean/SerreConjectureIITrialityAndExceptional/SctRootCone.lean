import SerreConjectureIITrialityAndExceptional.SctSimpleRoots

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

def check (x : Vec) : Bool :=
  let u := coefficients x
  let I : List (Fin 8) := [0,1,2,3,4,5,6,7]
  I.all (fun j => reconstruct u j == x j) &&
    (I.all (fun j => decide (0 ≤ u j ∧ u j ≤ marks j)) ||
      I.all (fun j => decide (-marks j ≤ u j ∧ u j ≤ 0)))

theorem exhaustive : roots.all check = true := by decide +kernel

theorem simpleCone (x : Vec) (hx : IsRoot x) :
    reconstruct (coefficients x) = x ∧
      ((∀ i, 0 ≤ coefficients x i ∧ coefficients x i ≤ marks i) ∨
       (∀ i, -marks i ≤ coefficients x i ∧ coefficients x i ≤ 0)) := by
  have h := List.all_eq_true.mp exhaustive _ ((membership _).mpr hx)
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  have v (i : Fin 8) : i ∈ ([0,1,2,3,4,5,6,7] : List (Fin 8)) := by fin_cases i <;> decide
  exact ⟨funext (fun i => h.1 i (v i)), h.2.imp (fun g i => g i (v i)) (fun g i => g i (v i))⟩

end SerreConjectureIITrialityAndExceptional.E8
