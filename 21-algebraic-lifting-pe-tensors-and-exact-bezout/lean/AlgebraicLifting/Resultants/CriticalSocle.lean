import AlgebraicLifting.Resultants.GenericRegular

/-! The universal ternary complete intersection has no socle in or above critical degree. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial

variable {R : Type*} [CommRing R] {d : Fin 3 → ℕ}

abbrev oneIdeal (x : Form R) := adjoinOne ⊥ x
abbrev twoIdeal (x y : Form R) := adjoinOne (oneIdeal x) y
abbrev threeIdeal (x y z : Form R) := adjoinOne (twoIdeal x y) z

theorem three_span (f : Fin 3 → Form R) :
    threeIdeal (f 0) (f 1) (f 2) = Ideal.span (Set.range f) := by
  apply le_antisymm
  · unfold threeIdeal twoIdeal oneIdeal adjoinOne
    simp only [bot_sup_eq,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    exact ⟨⟨Ideal.subset_span (Set.mem_range_self 0), Ideal.subset_span (Set.mem_range_self 1)⟩,
      Ideal.subset_span (Set.mem_range_self 2)⟩
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact old_mem (old_mem (new_mem _ _))
  · exact old_mem (new_mem _ _)
  exact new_mem _ _

theorem all_coordinates {n : ℕ} (hn : 0 < n) :
    noSocle (threeIdeal (X 0 : Form R) (X 1) (X 2)) n := by
  intro p hp _
  rw [three_span (X (R := R) (σ := Fin 3)),← Set.image_univ,mem_ideal_span_X_image]
  intro m hm
  by_contra! hz
  have he : m = 0 := by
    ext i
    exact hz i (Set.mem_univ _)
  exact mem_support_iff.mp hm (hp.coeff_eq_zero (by rw [he,map_zero]; exact hn.ne))

theorem graded_two {f g : Form R} {a b : ℕ} (hf : f.IsHomogeneous a) (hg : g.IsHomogeneous b) :
    gradedIdeal (twoIdeal f g) :=
  graded_adjoinOne (graded_adjoinOne graded_bot hf) hg

theorem stable_two {f g : Form R} {φ : Form R →+* Polynomial (Form R)}
    (hf : φ f = Polynomial.C f) (hg : φ g = Polynomial.C g) :
    stable (twoIdeal f g) φ :=
  stable_adjoin (stable_adjoin (stable_bot _) hf) hg

theorem step_last_coordinate (d : Fin 3 → ℕ) :
    cancellable (twoIdeal (X 0) (X 1) : Ideal (Form (CoefRing d))) (X 2) :=
  coordinate_cancel (stable_two (moveCoordinate_other (by decide)) (moveCoordinate_other (by decide)))

theorem step_middle_coordinate (d : Fin 3 → ℕ) :
    cancellable (twoIdeal (X 0) (genericForm d 0)) (X 1) := by
  apply cancel_swap
  · exact coordinate_cancel (stable_adjoin (stable_bot _) (moveCoordinate_other (by decide)))
  · exact generic_cancel (step_last_coordinate d)
      (stable_two (moveCoefficient_X _ _ _ _) (moveCoefficient_X _ _ _ _))

theorem step_first_coordinate (d : Fin 3 → ℕ) :
    cancellable (twoIdeal (genericForm d 0) (genericForm d 1)) (X 0) := by
  apply cancel_swap
  · apply cancel_swap
    · exact coordinate_cancel (stable_bot _)
    · apply generic_cancel (k := 1)
      · exact coordinate_cancel (stable_adjoin (stable_bot _) (moveCoordinate_other (by decide)))
      exact stable_adjoin (stable_bot _) (moveCoefficient_X _ _ _ _)
  · rw [oneIdeal,adjoin_swap]
    exact generic_cancel (step_middle_coordinate d)
      (stable_two (moveCoefficient_X _ _ _ _) (moveCoefficient_other _ _ (by decide)))

theorem noSocle_coordinates {n : ℕ} (h : d 0 ≤ n) :
    noSocle (threeIdeal (X 0) (X 1) (genericForm d 0)) n := by
  exact noSocle_step (graded_two (isHomogeneous_X _ _) (isHomogeneous_X _ _)) (generic_hom _ _)
    (step_last_coordinate d)
    (generic_cancel (step_last_coordinate d)
      (stable_two (moveCoefficient_X _ _ _ _) (moveCoefficient_X _ _ _ _)))
    (all_coordinates (by omega))

theorem noSocle_coordinate {n : ℕ} (h : d 0 + d 1 ≤ n+1) :
    noSocle (threeIdeal (X 0) (genericForm d 0) (genericForm d 1)) n := by
  apply noSocle_step (graded_two (isHomogeneous_X _ _) (generic_hom _ _))
    (generic_hom _ _) (step_middle_coordinate d)
    (generic_cancel (step_middle_coordinate d)
      (stable_two (moveCoefficient_X _ _ _ _) (moveCoefficient_other _ _ (by decide))))
  rw [twoIdeal,adjoin_swap]
  exact noSocle_coordinates (by omega)

theorem noSocle_generic {n : ℕ} (h : critical d ≤ n) :
    noSocle (Ideal.span (Set.range (genericForm d))) n := by
  rw [← three_span]
  apply noSocle_step (graded_two (generic_hom _ _) (generic_hom _ _))
    (generic_hom _ _) (step_first_coordinate d)
    (generic_cancel (step_first_coordinate d)
      (stable_two (moveCoefficient_other _ _ (by decide)) (moveCoefficient_other _ _ (by decide))))
  rw [twoIdeal,adjoin_swap,oneIdeal,adjoin_swap (⊥ : Ideal (Form (CoefRing d))) _ (X 0)]
  unfold critical at h
  exact noSocle_coordinate (by omega)

end AlgebraicLifting.Resultants
