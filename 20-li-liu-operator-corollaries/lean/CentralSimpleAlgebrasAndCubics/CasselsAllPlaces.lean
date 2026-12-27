import CentralSimpleAlgebrasAndCubics.CasselsObstruction
import CentralSimpleAlgebrasAndCubics.WildField
import CentralSimpleAlgebrasAndCubics.DyadicCubes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cubic
open Cyclic Window

theorem normalized_cube_two (P : LocalPoint 2 5 9 10 12) :
    ∃ u : LocalE 2, localChart P = (1+2*QuadraticAlgebra.omega)*u^3 := by
  let s : LocalE 2 := ⟨1,2⟩
  have hs : (1+2*QuadraticAlgebra.omega : LocalE 2) = s := by
    apply QuadraticAlgebra.ext <;> simp [s,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
  have hu : IsUnit s := by
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
    have he : s.norm = 3 := by simp [s,QuadraticAlgebra.norm_def]; ring
    rw [he]
    by_contra hh
    have h := mod_zero.mpr hh
    rw [map_ofNat] at h
    exact (by decide : (3 : ZMod 2) ≠ 0) h
  obtain ⟨r,hr⟩ := dyadic_cube s (by simp [s]) (by simp [s,map_ofNat]; rfl)
  obtain ⟨c,hc⟩ := chart_cube_two P
  have ht : IsUnit (r^3) := hr.symm ▸ hu
  have hi := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp ht
  obtain ⟨b,hb⟩ := hi
  refine ⟨c*↑b⁻¹,?_⟩
  rw [hs,← hr,← hc,← hb,← mul_pow,mul_left_comm,Units.mul_inv,mul_one]

attribute [local instance] localThreeDomain

theorem cassels_all_places :
    Soluble (5 : ℝ) 9 10 12 ∧ Nonempty CasselsAdeles ∧
    (∀ P : CasselsAdeles,
      (∃ u : LocalE 2, localChart (P 2) = (1+2*QuadraticAlgebra.omega)*u^3) ∧
      (∃ Z : LocalE 3, localChart (P 3) = (1+2*QuadraticAlgebra.omega)*Z ∧
        ∃ A : CSA.{0,0} WildField,
          Nonempty (A ≃ₐ[WildField] Symbol 18 (embedThree Z) wildRoot) ∧
          HasPeriod A 3 ∧ HasIndex (br A) 3) ∧
      (∀ p : ℕ, ∀ [Fact p.Prime], p ≠ 2 → p ≠ 3 →
        Harmless 18 (cgFirst (P p)) (cgSecond (P p))) ∧
      (∀ n ≥ 3, casselsLocalSum P n = ↑(1/3:ℚ) ∧ casselsLocalSum P n ≠ 0)) ∧
      ¬Soluble (5:ℚ) 9 10 12 := by
  obtain ⟨ha,hv,hg,hq⟩ := cassels_obstruction
  exact ⟨cassels_real,ha,fun P => ⟨normalized_cube_two (P 2),cassels_period_three (P 3),
    fun p _ h2 h3 => hg p h2 h3 (P p),hv P⟩,hq⟩

end Cubic
end CentralSimpleAlgebrasAndCubics
