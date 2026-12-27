import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbSpinorHensel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Surface
variable {p : ℕ} [Fact p.Prime]
theorem nonsquare_mul {a b : ZMod p} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) :
    IsSquare (a*b) := by
  have na : a ≠ 0 := by rintro rfl; exact ha ⟨0,by simp⟩
  have nb : b ≠ 0 := by rintro rfl; exact hb ⟨0,by simp⟩
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero na nb),map_mul,
    quadraticChar_neg_one_iff_not_isSquare.mpr ha,quadraticChar_neg_one_iff_not_isSquare.mpr hb]
  norm_num

theorem root_unit (hp : p ≠ 2) {a : ℤ_[p]} (ha : PadicInt.toZMod a ≠ 0)
    (sqh : IsSquare (PadicInt.toZMod a)) : ∃ z : ℤ_[p], z^2 = a := by
  obtain ⟨r,hr⟩ := sqh
  let b := (r.val : ℤ_[p])
  have hb : PadicInt.toZMod b = r := by simp [b]
  have ub : IsUnit b := by
    by_contra h
    exact ha (by rw [hr,← hb,Ternary.mod_zero.mpr h,mul_zero])
  apply Ternary.root_lift (a := b)
  rw [PadicInt.isUnit_iff.mp ((Ternary.two_unit hp).mul ub),one_pow,
    ← PadicInt.not_isUnit_iff,← Ternary.mod_zero,map_sub,map_pow,hb,hr,sq,sub_self]

end Surface
end OddOrderTranscendentalBrauerAndEnriquesTowers
