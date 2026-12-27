import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdEnergy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {G K : Type*} [Group G] [RCLike K]

theorem traceScale (t : K) (u : MonoidAlgebra K G) : traceG (t • u) = t * traceG u := rfl

theorem adjScale (t : K) (u : MonoidAlgebra K G) : adjG (t • u) = star t • adjG u := by
  ext g
  simp [adjCoeff, star_mul, mul_comm]

theorem energyScale (t : ℝ) (u : MonoidAlgebra K G) :
    energy ((t : K) • u) = t^2 * energy u := by
  rw [energy, adjScale, smul_mul_assoc, mul_smul_comm, traceScale, traceScale,
    RCLike.star_def, RCLike.conj_ofReal, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, energy]
  ring

theorem energyAtom (a : G) (t : K) (u : MonoidAlgebra K G) :
    energy (MonoidAlgebra.single a t * u) = ‖t‖ ^ 2 * energy u := by
  rw [energy, adjMul, adjSingle, ← mul_assoc, mul_assoc (adjG u),
    MonoidAlgebra.single_mul_single, inv_mul_cancel, RCLike.star_def, RCLike.conj_mul,
    ← RCLike.ofReal_pow]
  have s : MonoidAlgebra.single (1 : G) ((↑(‖t‖ ^ 2 : ℝ)) : K) =
      (↑(‖t‖ ^ 2 : ℝ) : K) • (1 : MonoidAlgebra K G) := by
    classical
    ext g
    by_cases h : (1 : G) = g <;> simp [MonoidAlgebra.one_def, h]
  rw [s, mul_smul_comm, mul_one, smul_mul_assoc, traceScale, RCLike.re_ofReal_mul, energy]

theorem energyBound (a : MonoidAlgebra K G) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, energy (a*x) ≤ C * energy x := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨1, le_rfl, fun x => by simpa [energyZero] using energyNonneg x⟩
  | single g r =>
    refine ⟨1+‖r‖^2, by linarith [sq_nonneg ‖r‖], fun x => ?_⟩
    rw [energyAtom, add_mul, one_mul]; exact le_add_of_nonneg_left (energyNonneg x)
  | add a b ha hb =>
    obtain ⟨A,pa,ea⟩ := ha
    obtain ⟨B,pb',eb⟩ := hb
    refine ⟨2*(A+B), by linarith, fun x => ?_⟩
    rw [add_mul]
    linarith [energyAdd (a*x) (b*x), ea x, eb x]

end KaplanskyCharZeroAndTorsionFreeGroupRings
