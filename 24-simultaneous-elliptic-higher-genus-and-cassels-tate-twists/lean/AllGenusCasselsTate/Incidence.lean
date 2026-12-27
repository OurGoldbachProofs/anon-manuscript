import AllGenusCasselsTate.Alternating
import AllGenusCasselsTate.Pfaffian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusCasselsTate

namespace Incidence
open Finset Matching

variable {α : Type} [DecidableEq α]

def transform (f : Finset α → F) (S : Finset α) := ∑ T ∈ S.powerset, f T

theorem inversion (f : Finset α → F) (S : Finset α) :
    transform (transform f) S = f S := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [transform]
  | insert a S ha ih =>
    let g : Finset α → F := fun T => f (insert a T)
    have h (T : Finset α) (ht : T ∈ S.powerset) :
        transform f (insert a T) = transform f T + transform g T :=
      sum_powerset_insert (fun e => ha ((mem_powerset.mp ht) e)) f
    unfold transform at *
    rw [sum_powerset_insert ha, sum_congr (s₁ := S.powerset) rfl h, sum_add_distrib, ← add_assoc,
       CharTwo.add_self_eq_zero,zero_add]
    exact ih g

theorem detect (f : Finset α → F) (S : Finset α) :
    (∃ T ⊆ S, transform f T ≠ 0) ↔ ∃ T ⊆ S, f T ≠ 0 := by
  have imp (g : Finset α → F) (h : ∃ T ⊆ S, transform g T ≠ 0) :
      ∃ T ⊆ S, g T ≠ 0 := by
    obtain ⟨T,ht,he⟩ := h
    by_contra! hn
    exact he (sum_eq_zero fun U hu => hn U ((mem_powerset.mp hu).trans ht))
  refine ⟨imp f, fun h => imp (transform f) ?_⟩
  simpa only [inversion] using h

variable {ι : Type} [LinearOrder ι] [Fintype ι]

noncomputable def weightAt (d : Finset α → ℕ) (A : Finset α → Matrix ι ι F)
    (t : ℕ) (T : Finset α) : F := if d T = 2*t then pf (A T) else 0

theorem simultaneous_iff (S : Finset α) (d : Finset α → ℕ)
    (A : Finset α → Matrix ι ι F) (t : ℕ)
    (sym : ∀ T, (A T).IsSymm) (diag : ∀ T i, A T i i = 0) :
    (∃ T ⊆ S, transform (weightAt d A t) T ≠ 0) ↔
      ∃ T ⊆ S, d T = 2*t ∧ Function.Injective (A T).mulVec := by
  rw [detect]
  simp only [weightAt, ← nonsingular _ (sym _) (diag _)]
  refine exists_congr fun T => and_congr_right fun _ => ?_
  split <;> simp_all

end Incidence

end AllGenusCasselsTate
