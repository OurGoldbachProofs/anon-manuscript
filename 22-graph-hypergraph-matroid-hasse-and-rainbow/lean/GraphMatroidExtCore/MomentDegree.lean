import GraphMatroidExtCore.Deletion
import Mathlib.Data.Finset.Powerset

namespace GraphMatroidExt
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

def moment (f : (I → B) → B) (S : Finset I) :=
  ∑ x, f x * ∏ i ∈ S, x i

/-- Boolean algebraic normal form via the lower subset sum. -/
def anf (f : (I → B) → B) (T : Finset I) :=
  ∑ x, f x * ∏ i ∈ Tᶜ, (1 + x i)

theorem momentExpansion (f : (I → B) → B) (S : Finset I) :
    moment f S = ∑ U ∈ S.powerset, anf f Uᶜ := by
  unfold moment anf
  simp_rw [compl_compl]
  rw [sum_comm (s := S.powerset)]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, ← prod_one_add (f := fun i => 1 + x i)]
  simp only [← add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem degreeFilter (f : (I → B) → B) (d : ℕ)
    (hd : ∀ T, anf f T ≠ 0 → T.card ≤ d) (S : Finset I)
    (hs : S.card + d ≤ Fintype.card I) :
    moment f S = anf f Sᶜ := by
  rw [momentExpansion]
  apply sum_eq_single_of_mem S (mem_powerset.mpr (Subset.refl _))
  intro U hu hne
  by_contra nz
  have h := hd Uᶜ nz
  apply hne
  refine Finset.eq_of_subset_of_card_le (mem_powerset.mp hu) ?_
  have := card_compl_add_card U
  omega

theorem minimumMoment (f : (I → B) → B) (T : Finset I) (ht : anf f T ≠ 0)
    (hd : ∀ R, anf f R ≠ 0 → R.card ≤ T.card) :
    moment f Tᶜ ≠ 0 ∧ Tᶜ.card = Fintype.card I - T.card ∧
    (∀ S, moment f S ≠ 0 → Fintype.card I - T.card ≤ S.card) ∧
    (∀ S, S.card = Fintype.card I - T.card → moment f S = anf f Sᶜ) := by
  refine ⟨?_,card_compl T,?_,?_⟩
  · rw [degreeFilter f _ hd _ (card_compl_add_card T).le,compl_compl]
    exact ht
  · intro S hs
    by_contra! bad
    rw [degreeFilter f _ hd S (by omega)] at hs
    have := hd Sᶜ hs
    have := card_compl_add_card S
    omega
  · intro S hs
    have := card_le_univ T
    exact degreeFilter f _ hd S (by omega)

end GraphMatroidExt
