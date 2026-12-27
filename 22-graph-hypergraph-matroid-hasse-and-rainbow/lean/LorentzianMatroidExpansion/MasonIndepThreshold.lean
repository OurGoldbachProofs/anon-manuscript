module
public import LorentzianMatroidExpansion.MasonIndepLorentzian

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

/-! The number of nonloop parallel classes in each contraction is the
exact local threshold for homogenization to an arbitrary prescribed degree. -/

variable {I C : Type} [Fintype I]

theorem capFormSum {J : Type} [Fintype J] (A : Kernel I) (x : Vec I) (v : J → Vec I) :
    form A x (∑ j, v j) = ∑ j, form A x (v j) := by
  have e (i : I) : (∑ j, v j) i = ∑ j, v j i := Finset.sum_apply i univ v
  simp only [form, e, mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable [DecidableEq I]
section
variable [DecidableEq C]

theorem cappedNecessary (s : Finset I) (c : I → C) (k : ℕ) (hk : 2 ≤ k)
    (h : OnePos (cappedGraph s c k)) : (s.image c).card ≤ k := by
  let V := ↥(s.image c)
  have chooseRep : ∀ t : V, ∃ i ∈ s, c i = t.val := fun t => mem_image.mp t.property
  choose r hr he using chooseRep
  let A := cappedGraph s c k
  let m : ℝ := (s.image c).card
  let u : V → Option I := fun t => some (r t)
  let y : Vec (Option I) := ∑ t : V, point (u t)
  have card : (Fintype.card V : ℝ) = m := by simp [V, m]
  have sym : Symm A := by
    intro i j
    unfold A
    rw [cappedGram, cappedGram]
    simp only [mul_comm]
  have row (i : Option I) : form A (point i) y = ∑ t : V, A i (u t) := by
    unfold y
    rw [capFormSum]
    simp only [form_point]
  have xy : form A (point none) y = m * ((k:ℝ) - 1) := by
    rw [row]
    simp [A, cappedGraph, u, hr, card]
    ring
  have yy : form A y y = m * (m - 1) := by
    rw [show form A y y = ∑ t : V, form A y (point (u t)) from
      capFormSum A y (fun t => point (u t))]
    have each (t : V) : form A y (point (u t)) = m - 1 := by
      rw [sym.flip, row]
      have e (a : V) : A (u t) (u a) = 1 - (if t = a then 1 else 0) := by
        by_cases ht : t = a <;> simp [A, cappedGraph, u, hr, he, ht]
      simp_rw [e]
      rw [sum_sub_distrib]
      simp [card]
    simp [each, card]
    ring
  have xx : form A (point none) (point none) = (k:ℝ) * (k-1) := by
    rw [form_point]
    rfl
  have hk' : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hn : 0 < form A (point none) (point none) := by
    rw [xx]
    exact mul_pos (by linarith) (by linarith)
  have hq : form A (point none) (point none) * form A y y ≤ form A (point none) y ^ 2 :=
    h _ _ hn
  rw [xx, xy, yy] at hq
  by_contra! hlt
  have hmk : (k:ℝ) < m := Nat.cast_lt.mpr hlt
  have hpos : 0 < m * ((k:ℝ) - 1) * (m-k) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith only [hq, hpos]

theorem cappedCriterion (s : Finset I) (c : I → C) (k : ℕ) (hk : 2 ≤ k) :
    OnePos (cappedGraph s c k) ↔ (s.image c).card ≤ k :=
  ⟨cappedNecessary s c k hk, cappedOne s c k⟩

end

open scoped Classical in
theorem indep_link_iff {M : Matroid I} {s : Multiset (Option I)} (hs : Eligible M s) :
    OnePos (hess (indepTable M) s) ↔
    ((extensions M s).image (extensionClass M s)).card ≤ s.count none + 2 := by
  refine ⟨fun h => ?_, indep_link_one hs⟩
  rw [indep_hessian hs] at h
  apply cappedNecessary _ _ _ (by omega)
  have hpos : 0 < ((s.count none).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  simpa only [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] using
    h.scale (inv_pos.mpr hpos).le

open scoped Classical in
theorem indepTable_criterion (M : Matroid I) (d : ℕ) :
    Lorentzian d (indepTable M) ↔
      ∀ s : Multiset (Option I), s.card + 2 = d → Eligible M s →
      ((extensions M s).image (extensionClass M s)).card ≤ s.count none + 2 := by
  refine ⟨fun h s he hs => (indep_link_iff hs).mp (h.test s he),
    fun h => ⟨indepTable_nn M, indepTable_exchange M d, ?_⟩⟩
  intro s he
  by_cases hs : Eligible M s
  · exact indep_link_one hs (h s he hs)
  · rw [indep_invalid hs]
    exact one_zero

end LorentzianMatroidExpansion
