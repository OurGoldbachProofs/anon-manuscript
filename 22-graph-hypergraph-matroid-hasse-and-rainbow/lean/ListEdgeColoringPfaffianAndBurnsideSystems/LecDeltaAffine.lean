import ListEdgeColoringPfaffianAndBurnsideSystems.LecDeltaField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Delta

variable {I K A : Type} [Fintype I] [DecidableEq I] [Field K] [Fintype K]

theorem sum_product_small (s : Finset A) (L : A → MvPolynomial I K)
    (h : ∀ a ∈ s, (L a).totalDegree ≤ 1)
    (hs : s.card < Fintype.card I * (Fintype.card K - 1)) :
    (∑ x : I → K, ∏ a ∈ s, MvPolynomial.eval x (L a)) = 0 := by
  simpa using sum_small ((bound_product s L h).trans_lt hs)

variable [DecidableEq A]

/-- At or below the threshold, a change of constants in linear factors cannot
alter the complete sum. Only the term using all linear parts can contribute. -/
theorem sum_affine (s : Finset A) (L : A → MvPolynomial I K) (c : A → K)
    (h : ∀ a ∈ s, (L a).totalDegree ≤ 1)
    (hs : s.card ≤ Fintype.card I * (Fintype.card K - 1)) :
    (∑ x : I → K, ∏ a ∈ s, (MvPolynomial.eval x (L a) + c a)) =
    ∑ x : I → K, ∏ a ∈ s, MvPolynomial.eval x (L a) := by
  simp only [Finset.prod_add (fun a => MvPolynomial.eval _ (L a)) c s]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem s (Finset.mem_powerset_self s)]
  · simp
  intro t ht hne
  have hsub := Finset.mem_powerset.mp ht
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  rw [← Finset.sum_mul, sum_product_small t L (fun a ha => h a (hsub ha)) (hlt.trans_le hs),
    zero_mul]

end Lec.Delta
