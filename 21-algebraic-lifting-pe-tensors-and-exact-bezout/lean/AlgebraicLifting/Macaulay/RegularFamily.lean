import AlgebraicLifting.Macaulay.RegularSocle

/-! Subfamilies of universal forms and coordinates, and the exact socle threshold. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Finset
open Resultants (adjoinOne old_mem new_mem mem_adjoinOne cancel_exchange cancel_swap
  cancellable cancellable_pow stable stable_bot stable_adjoin translate_cancel)

variable {n : ℕ}

/-- The coordinate and equation indices may overlap. Only their total number matters. -/
def familyIdeal (d : Fin n → ℕ) (A B : Finset (Fin n)) : Ideal (Form n (CoefRing d)) :=
  Ideal.span (X '' (A : Set (Fin n))) ⊔ Ideal.span (genericForm d '' (B : Set (Fin n)))

variable {d : Fin n → ℕ} {A B : Finset (Fin n)} {i j : Fin n}

theorem family_empty (d : Fin n → ℕ) : familyIdeal d ∅ ∅ = ⊥ := by
  simp [familyIdeal]

theorem family_coordinate (d : Fin n → ℕ) (A B : Finset (Fin n)) (i : Fin n) :
    familyIdeal d (insert i A) B = adjoinOne (familyIdeal d A B) (X i) := by
  rw [familyIdeal,coe_insert,Set.image_insert_eq,Ideal.span_insert]
  rw [sup_assoc,sup_comm (Ideal.span {X i})]
  rfl

theorem family_equation (d : Fin n → ℕ) (A B : Finset (Fin n)) (j : Fin n) :
    familyIdeal d A (insert j B) = adjoinOne (familyIdeal d A B) (genericForm d j) := by
  rw [familyIdeal,coe_insert,Set.image_insert_eq,Ideal.span_insert]
  rw [sup_comm (Ideal.span {genericForm d j}),← sup_assoc]
  rfl

theorem family_graded (d : Fin n → ℕ) (A B : Finset (Fin n)) : gradedIdeal (familyIdeal d A B) := by
  induction B using Finset.induction_on with
  | empty =>
    induction A using Finset.induction_on with
    | empty => rw [family_empty]; exact graded_bot
    | insert i A _ ih =>
      rw [family_coordinate]
      exact graded_adjoinOne ih (isHomogeneous_X _ _)
  | insert j B _ ih =>
    rw [family_equation]
    exact graded_adjoinOne ih (generic_hom _ _)

theorem family_stable {φ : Form n (CoefRing d) →+* Polynomial (Form n (CoefRing d))}
    (hX : ∀ i ∈ A, φ (X i) = Polynomial.C (X i))
    (hF : ∀ j ∈ B, φ (genericForm d j) = Polynomial.C (genericForm d j)) :
    stable (familyIdeal d A B) φ := by
  have he : φ '' (X '' (A : Set (Fin n))) =
      Polynomial.C '' (X '' (A : Set (Fin n))) := by
    rw [Set.image_image,Set.image_image]
    exact Set.image_congr hX
  have hf : φ '' (genericForm d '' (B : Set (Fin n))) =
      Polynomial.C '' (genericForm d '' (B : Set (Fin n))) := by
    rw [Set.image_image,Set.image_image]
    exact Set.image_congr hF
  simp only [stable,familyIdeal,Ideal.map_sup,Ideal.map_span,he,hf,le_refl]

theorem family_cancel (hj : j ∉ B) (hi : cancellable (familyIdeal d A B) (X i)) :
    cancellable (familyIdeal d A B) (genericForm d j) :=
  generic_cancel hi (family_stable (fun k _ => moveCoefficient_X _ _ _ k)
    (fun _ hk => moveCoefficient_other d i (fun h => hj (h.symm ▸ hk))))

theorem free_coordinate (A : Finset (Fin n)) (h : A.card < n) : ∃ i : Fin n, i ∉ A := by
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card < (univ : Finset (Fin n)).card by simpa using h)
  exact ⟨i,hi⟩

/-- Swapping a coordinate past one equation trades one equation index
for one coordinate index, keeping the same bound on the total number. -/
theorem coordinate_regular (d : Fin n → ℕ) (hi : i ∉ A) (h : A.card + B.card < n) :
    cancellable (familyIdeal d A B) (X i) := by
  induction B using Finset.induction_on generalizing A i with
  | empty =>
    apply coordinate_cancel
    exact family_stable (fun _ hk => moveCoordinate_other (fun e => hi (e.symm ▸ hk)))
      (by simp)
  | insert j B hj ih =>
    rw [card_insert_of_notMem hj] at h
    rw [family_equation]
    apply cancel_swap (ih hi (by omega))
    rw [← family_coordinate]
    have hc : (insert i A).card + B.card < n := by rw [card_insert_of_notMem hi]; omega
    obtain ⟨k,hk⟩ := free_coordinate (insert i A) (by omega)
    exact family_cancel hj (ih hk hc)

theorem coordinates_socle (d : Fin n → ℕ) {m : ℕ} (hm : 0 < m) :
    noSocle (familyIdeal d univ ∅) m := by
  intro p hp _
  rw [familyIdeal,coe_empty,Set.image_empty,Ideal.span_empty,sup_bot_eq,
    coe_univ,mem_ideal_span_X_image]
  intro t ht
  by_contra! hz
  have he : t = 0 := by
    ext i
    exact hz i (Set.mem_univ _)
  exact mem_support_iff.mp ht (hp.coeff_eq_zero (by rw [he,map_zero]; exact hm.ne))

/-- Each exchange of a coordinate for an equation of degree d raises the
threshold by d - 1. -/
theorem family_socle (hd : ∀ i, 0 < d i) (hc : A.card + B.card = n)
    {m : ℕ} (hm : (∑ i ∈ B, (d i - 1)) + 1 ≤ m) :
    noSocle (familyIdeal d A B) m := by
  induction B using Finset.induction_on generalizing A m with
  | empty =>
    rw [eq_univ_of_card A (by simpa using hc)]
    exact coordinates_socle d (by simp only [sum_empty] at hm; omega)
  | insert j B hj ih =>
    rw [card_insert_of_notMem hj] at hc
    rw [sum_insert hj] at hm
    obtain ⟨i,hi⟩ := free_coordinate A (by omega)
    have hr : cancellable (familyIdeal d A B) (X i) := coordinate_regular d hi (by omega)
    rw [family_equation]
    apply noSocle_step (family_graded _ _ _) (generic_hom _ _) hr (family_cancel hj hr)
    rw [← family_coordinate]
    apply ih
    · rw [card_insert_of_notMem hi]
      omega
    have := hd j
    omega

theorem noSocle_generic {m : ℕ} (hd : ∀ i, 0 < d i) (h : critical d ≤ m) :
    noSocle (Ideal.span (Set.range (genericForm d))) m := by
  have he : familyIdeal d ∅ univ = Ideal.span (Set.range (genericForm d)) := by
    simp [familyIdeal]
  rw [← he]
  exact family_socle hd (by simp) h

end AlgebraicLifting.Macaulay
