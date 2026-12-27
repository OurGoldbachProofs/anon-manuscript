import CentralSimpleAlgebrasAndCubics.Quaternion
import CentralSimpleAlgebrasAndCubics.QuaternionChange

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Surface

variable {F : Type*} [Field F] {M b : F}

def reducedNorm (q : QAlg M b) : F :=
  (q.re^2-M*q.imI^2) - b*(q.imJ^2-M*q.imK^2)

theorem conjugate_product (q : QAlg M b) : star q * q = reducedNorm q • (1 : QAlg M b) := by
  apply QuaternionAlgebra.ext <;> simp [reducedNorm] <;> ring

theorem matrix_zero_norm (e : QAlg M b ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) :
    ∃ q : QAlg M b, q ≠ 0 ∧ reducedNorm q = 0 := by
  let J : Matrix (Fin 2) (Fin 2) F := !![0,1;0,0]
  have hj : J ≠ 0 := fun h => one_ne_zero (congrArg (fun m => m 0 1) h)
  have hj' : J * J = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J,Matrix.mul_apply,Fin.sum_univ_two]
  let q := e.symm J
  have hq : q ≠ 0 := (map_ne_zero_iff _ e.symm.injective).mpr hj
  have hq' : q*q = 0 := by rw [show q = e.symm J from rfl, ← map_mul, hj',map_zero]
  have he : reducedNorm q • q = 0 := by
    conv => lhs; rhs; rw [← one_mul q]
    rw [← smul_mul_assoc, ← conjugate_product, mul_assoc, hq', mul_zero]
  exact ⟨q,hq,(smul_eq_zero.mp he).resolve_right hq⟩

theorem norm_anis {a c : F} (hm : ¬IsSquare M) (h : a^2 - M*c^2 = 0) :
    a = 0 ∧ c = 0 := by
  by_cases hc : c = 0
  · simpa [hc] using h
  exact (hm ⟨a/c, by rw [← sq,div_pow,sub_eq_zero.mp h,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 hc)]⟩).elim

theorem split_to_norm [NeZero (2 : F)] (hn : M ≠ 0) (e : QAlg M b ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) :
    ∃ s t : F, b = s^2 - M*t^2 := by
  by_cases hm : IsSquare M
  · obtain ⟨r,hr⟩ := hm
    have h : r ≠ 0 := fun h => hn (by rw [hr,h,zero_mul])
    refine ⟨(b+1)/2,(b-1)/(2*r),?_⟩
    rw [hr]
    field_simp
    ring
  obtain ⟨q,hq,he⟩ := matrix_zero_norm e
  let d := q.imJ^2-M*q.imK^2
  have hd : d ≠ 0 := by
    intro h
    obtain ⟨hj,hk⟩ := norm_anis hm h
    have e : q.re^2-M*q.imI^2 = 0 := by
      unfold reducedNorm at he
      rw [hj,hk] at he
      simpa using he
    obtain ⟨hr,hi⟩ := norm_anis hm e
    exact hq (QuaternionAlgebra.ext hr hi hj hk)
  refine ⟨(q.re*q.imJ-M*q.imI*q.imK)/d,(q.imI*q.imJ-q.re*q.imK)/d,?_⟩
  rw [div_pow,div_pow,← mul_div_assoc,← sub_div,eq_div_iff (pow_ne_zero 2 hd)]
  unfold d
  unfold reducedNorm at he
  linear_combination -(q.imJ^2-M*q.imK^2)*he

theorem split_iff_norm [NeZero (2 : F)] (hm : M ≠ 0) (hb : b ≠ 0) :
    Nonempty (QAlg M b ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) ↔ ∃ s t : F, b = s^2 - M*t^2 := by
  constructor
  · rintro ⟨e⟩
    exact split_to_norm hm e
  rintro ⟨s,t,h⟩
  have e := normRatio hb (one_ne_zero : (1:F) ≠ 0) s t (m := M) (by rwa [div_one])
  exact ⟨e.trans ((QuaternionAlgebra.swapEquiv M 1).trans
    (splitQuaternion 1 one_ne_zero (by simp) hm))⟩

end Surface
end CentralSimpleAlgebrasAndCubics
