import ZariskiCancellationCharZeroDimThree.ZczDSecondDifferential

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k : Type} [Field k]

theorem shear₂_moves (k : Type) [Field k] : shear₂ k ≠ Polynomial.CAlgHom := by
  intro h
  apply vertical₂_ne_zero k
  apply Derivation.ext
  intro a
  exact expTangent_kills_fixed (shear₂_action k) (a := a) (by rw [h]; rfl)

theorem fixed_axis₂ (k : Type) [Field k] :
    expFixed (shear₂ k) = (Polynomial.aeval (x₂ k) : Polynomial k →ₐ[k] A₂ k).range := by
  apply le_antisymm
  · exact fun a ha => ⟨axis₂ k a, axis₂_retraction ha⟩
  · rintro _ ⟨p, rfl⟩
    have hx : x₂ k ∈ expFixed (shear₂ k) := by
      rw [mem_expFixed, shear₂, point₂_x (R := Polynomial (A₂ k))]
    change Polynomial.aeval (x₂ k) p ∈ expFixed (shear₂ k)
    induction p using Polynomial.induction_on with
    | C c => rw [Polynomial.aeval_C]; exact (expFixed _).algebraMap_mem c
    | add _ _ hp hq => rw [map_add]; exact (expFixed _).add_mem hp hq
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
      exact (expFixed _).mul_mem ih hx

variable [CharZero k]

theorem second_kernel {D : Derivation k (A₂ k) (A₂ k)} (hD : IsLND D)
    (hn : D ≠ 0) : lndKer D = expFixed (shear₂ k) := by
  let : HasUniqueDiv (A₂ k) := HasUniqueDiv.of_isTorsionFree k (A₂ k)
  rw [proportional_kernel (second_rigid hD) hn, expFixed_tangent_kernel (shear₂_action k)]
  rfl

theorem second_ML_fixed : ML k (A₂ k) = expFixed (shear₂ k) := by
  apply le_antisymm
  · rw [← second_kernel (vertical₂_isLND k) (vertical₂_ne_zero k)]
    exact ML_le_lndKer (vertical₂_isLND k)
  · intro a ha
    apply mem_ML.mpr
    intro D hD
    by_cases h : D = 0
    · rw [h]; rfl
    rw [← second_kernel hD h] at ha
    exact ha

theorem second_DK_fixed : DK k (A₂ k) = expFixed (shear₂ k) := by
  apply le_antisymm
  · exact DK_le_iff.mpr fun _ hn hD => (second_kernel hD hn).le
  · rw [← second_kernel (vertical₂_isLND k) (vertical₂_ne_zero k)]
    exact lndKer_le_DK (vertical₂_ne_zero k) (vertical₂_isLND k)

theorem second_ML_exp_fixed : ML_exp k (A₂ k) = expFixed (shear₂ k) := by
  let : HasUniqueDiv (A₂ k) := HasUniqueDiv.of_isTorsionFree k (A₂ k)
  exact le_antisymm (ML_exp_le_fixed (shear₂_action k))
    (second_ML_fixed.ge.trans ML_le_ML_exp)

theorem second_DK_exp_fixed : DK_exp k (A₂ k) = expFixed (shear₂ k) := by
  let : HasUniqueDiv (A₂ k) := HasUniqueDiv.of_isTorsionFree k (A₂ k)
  exact le_antisymm (DK_exp_le_DK.trans second_DK_fixed.le)
    (expFixed_le_DK (shear₂_action k) (shear₂_moves k))

theorem second_invariants (k : Type) [Field k] [CharZero k] :
    let S := (Polynomial.aeval (x₂ k) : Polynomial k →ₐ[k] A₂ k).range
    ML k (A₂ k) = S ∧ DK k (A₂ k) = S ∧ ML_exp k (A₂ k) = S ∧ DK_exp k (A₂ k) = S :=
  ⟨second_ML_fixed.trans (fixed_axis₂ k), second_DK_fixed.trans (fixed_axis₂ k),
    second_ML_exp_fixed.trans (fixed_axis₂ k), second_DK_exp_fixed.trans (fixed_axis₂ k)⟩

end ZariskiCancellationCharZeroDimThree.Danielewski
