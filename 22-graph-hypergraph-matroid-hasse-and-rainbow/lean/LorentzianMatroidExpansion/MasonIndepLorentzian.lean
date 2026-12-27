module
public import LorentzianMatroidExpansion.MasonIndepLinks
public import LorentzianMatroidExpansion.MasonIndepGram

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

variable {I : Type} [DecidableEq I] {M : Matroid I} {s : Multiset (Option I)}

theorem indep_invalid (hs : ¬ Eligible M s) :
    hess (indepTable M) s = fun _ _ => 0 := by
  funext i j
  have h : ¬ Eligible M (i ::ₘ j ::ₘ s) := fun h => hs h.tail.tail
  simp [hess, indepTable, h]

variable [Fintype I]

open scoped Classical in
theorem indep_hessian (hs : Eligible M s) :
    hess (indepTable M) s = fun i j =>
      ((s.count none).factorial : ℝ) *
        cappedGraph (extensions M s) (extensionClass M s) (s.count none + 2) i j := by
  funext i j
  cases i with
  | none =>
    cases j with
    | none =>
      simp [hess, indepTable, eligible_none, hs, Nat.factorial_succ, cappedGraph]
      ring
    | some j =>
      by_cases h : Eligible M (some j ::ₘ s)
      · simp [hess, indepTable, eligible_none, h, Nat.factorial_succ, cappedGraph, mem_extensions]
        ring
      · simp [hess, indepTable, eligible_none, h, cappedGraph, mem_extensions]
  | some i =>
    cases j with
    | none =>
      unfold hess
      rw [Multiset.cons_swap]
      by_cases h : Eligible M (some i ::ₘ s)
      · simp [indepTable, eligible_none, h, Nat.factorial_succ, cappedGraph, mem_extensions]
        ring
      · simp [indepTable, eligible_none, h, cappedGraph, mem_extensions]
    | some j =>
      simp [hess, indepTable, eligible_pair, cappedGraph, mem_extensions, mul_ite]

open scoped Classical in
theorem indep_link_one (hs : Eligible M s)
    (hc : ((extensions M s).image (extensionClass M s)).card ≤ s.count none + 2) :
    OnePos (hess (indepTable M) s) := by
  rw [indep_hessian hs]
  exact (cappedOne _ _ _ hc).scale (Nat.cast_nonneg _)

theorem indepTable_lorentzian_of_le (M : Matroid I) {d : ℕ} (hd : Fintype.card I ≤ d) :
    Lorentzian d (indepTable M) where
  nn := indepTable_nn M
  exch := indepTable_exchange M d
  test s h := by
    by_cases hs : Eligible M s
    · exact indep_link_one hs (card_image_le.trans (extension_bound hs (h ▸ hd)))
    · rw [indep_invalid hs]
      exact one_zero

/-- The homogenized independence polynomial of any finite matroid is Lorentzian. -/
theorem indepTable_lorentzian (M : Matroid I) :
    Lorentzian (Fintype.card I) (indepTable M) :=
  indepTable_lorentzian_of_le M le_rfl

end LorentzianMatroidExpansion
