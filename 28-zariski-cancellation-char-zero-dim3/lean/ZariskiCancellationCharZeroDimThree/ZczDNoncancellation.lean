import ZariskiCancellationCharZeroDimThree.ZczDDifferentials
import ZariskiCancellationCharZeroDimThree.ZczDRigidity
import ZariskiCancellationCharZeroDimThree.ZczLInvariantMap
import ZariskiCancellationCharZeroDimThree.ZczEObstruction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable (k : Type) [Field k] [CharZero k]

theorem x₂_mem_ML : x₂ k ∈ ML k (A₂ k) :=
  mem_ML.mpr fun _ h => second_rigid h

theorem ML_A₂_nonconstant : ML k (A₂ k) ≠ ⊥ := by
  intro h
  have hx := x₂_mem_ML k
  rw [h] at hx
  obtain ⟨c, hc⟩ := hx
  exact x₂_not_scalar c hc

theorem x₂_mem_ML_exp : x₂ k ∈ ML_exp k (A₂ k) := by
  let : HasUniqueDiv (A₂ k) := HasUniqueDiv.of_isTorsionFree k (A₂ k)
  exact ML_le_ML_exp (x₂_mem_ML k)

theorem ML_exp_A₂_nonconstant : ML_exp k (A₂ k) ≠ ⊥ := by
  intro h
  have hx := x₂_mem_ML_exp k
  rw [h] at hx
  obtain ⟨c, hc⟩ := hx
  exact x₂_not_scalar c hc

theorem A₂_not_polynomial (σ : Type) : IsEmpty (A₂ k ≃ₐ[k] MvPolynomial σ k) :=
  ML_exp_obstruction σ (ML_exp_A₂_nonconstant k)

theorem nonisomorphic : IsEmpty (A₁ k ≃ₐ[k] A₂ k) :=
  ⟨fun e => ML_A₂_nonconstant k ((ML_bot_iff_of_equiv e).mp (ML_A₁ k))⟩

/-- A cylinder isomorphism need not descend to the two coefficient rings. -/
theorem noncancellation :
    Nonempty (Polynomial (A₁ k) ≃ₐ[k] Polynomial (A₂ k)) ∧ ¬ Nonempty (A₁ k ≃ₐ[k] A₂ k) :=
  ⟨⟨cylinderField k⟩, fun ⟨e⟩ => (nonisomorphic k).false e⟩

end ZariskiCancellationCharZeroDimThree.Danielewski
