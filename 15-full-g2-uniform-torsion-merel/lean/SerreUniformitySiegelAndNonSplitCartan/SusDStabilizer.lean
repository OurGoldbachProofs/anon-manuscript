import SerreUniformitySiegelAndNonSplitCartan.SusDPoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

open Matrix
open MulAction Projectivization
variable {K : Type} [Field K]

theorem no_unipotent {p : ℕ} [Fact p.Prime] [CharP K p]
    (g : GL (Fin 2) K) (hc : p.Coprime (orderOf g))
    (hd : GeneralLinearGroup.det g = 1)
    (v : Fin 2 → K) (hv : v ≠ 0) (he : g.val *ᵥ v = v) : g = 1 := by
  have hdet : g.val.det = 1 := congrArg Units.val hd
  have hr := (eigen_test g.val 1).mp ⟨v,hv,by rw [he,one_smul]⟩
  have ht : g.val.trace = 2 * 1 := by rw [hdet] at hr; linear_combination -hr
  obtain ⟨s,hs⟩ := repeated_scalar g hc 1 ht (by rw [hdet,one_pow])
  rw [hs,Matrix.smul_mulVec,Matrix.one_mulVec] at he
  have h1 : s = 1 := smul_left_injective K hv (he.trans (one_smul K v).symm)
  apply Units.ext
  rw [hs,h1,one_smul]
  rfl

theorem stabilizer_commute {p : ℕ} [Fact p.Prime] [CharP K p]
    (g h : GL (Fin 2) K) (hc : p.Coprime (orderOf ((g*h)⁻¹*(h*g))))
    (x : Projectivization K (Fin 2 → K)) (hg : g • x = x) (hh : h • x = x) :
    g * h = h * g := by
  induction x using Projectivization.ind with
  | h v hv =>
    obtain ⟨a,ha⟩ := (fixed_mk _ _ hv).mp hg
    obtain ⟨b,hb⟩ := (fixed_mk _ _ hv).mp hh
    have he : (h*g).val *ᵥ v = (g*h).val *ᵥ v := by
      rw [Units.val_mul,Units.val_mul,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
        ha,hb,Matrix.mulVec_smul,Matrix.mulVec_smul,ha,hb,smul_comm]
    apply inv_mul_eq_one.mp
    refine no_unipotent _ hc ?_ v hv ?_
    swap
    · rw [Units.val_mul,← Matrix.mulVec_mulVec,he,Matrix.mulVec_mulVec,
        ← Units.val_mul,inv_mul_cancel]
      exact Matrix.one_mulVec v
    · rw [map_mul,map_inv,map_mul,map_mul,mul_comm (GeneralLinearGroup.det h),inv_mul_cancel]

theorem scalar_action (g : GL (Fin 2) K) (a : K)
    (ha : g.val = a • (1 : Matrix (Fin 2) (Fin 2) K)) (x : Projectivization K (Fin 2 → K)) :
    g • x = x := by
  induction x using Projectivization.ind with
  | h v hv =>
    apply (fixed_mk _ _ hv).mpr
    exact ⟨a,by rw [ha,Matrix.smul_mulVec,Matrix.one_mulVec]⟩

end SerreUniformitySiegelAndNonSplitCartan
