import SerreUniformitySiegelAndNonSplitCartan.SusDCentralizer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

open Matrix
open MulAction Projectivization
variable {K : Type} [Field K]

theorem eigen_test (A : Matrix (Fin 2) (Fin 2) K) (r : K) :
    (∃ v : Fin 2 → K, v ≠ 0 ∧ A *ᵥ v = r • v) ↔
      r ^ 2 = - A.det + A.trace * r := by
  have e : (A - r • (1 : Matrix (Fin 2) (Fin 2) K)).det =
      r^2 - (- A.det + A.trace * r) := by
    simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
    ring
  let B := A - r • (1 : Matrix (Fin 2) (Fin 2) K)
  have he : (¬ Function.Injective B.mulVec) ↔ r ^ 2 = - A.det + A.trace * r := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,e]
    simp [sub_eq_zero]
  rw [← he]
  constructor
  · rintro ⟨v,hv,h⟩ hinj
    apply hv
    apply hinj
    unfold B; rw [Matrix.mulVec_zero,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,h,sub_self]
  · intro h
    unfold Function.Injective at h
    push Not at h
    obtain ⟨v,w,hvw,hne⟩ := h
    refine ⟨v-w,sub_ne_zero.mpr hne,?_⟩
    have hz : B *ᵥ (v-w) = 0 := by rw [Matrix.mulVec_sub,hvw,sub_self]
    unfold B at hz; rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at hz
    exact hz

theorem repeated_scalar {p : ℕ} [Fact p.Prime] [CharP K p]
    (g : GL (Fin 2) K) (hc : p.Coprime (orderOf g))
    (r : K) (ht : g.val.trace = 2*r) (hd : g.val.det = r^2) :
    ∃ s : K, g.val = s • (1 : Matrix (Fin 2) (Fin 2) K) := by
  have hz : (g.val - r • (1 : Matrix (Fin 2) (Fin 2) K))^2 = 0 := by
    rw [sq,sub_mul,mul_sub,mul_sub,two_square,ht,hd, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul,one_mul,one_mul,mul_one]
    module
  have hp := pow_eq_zero_of_le (Fact.out : p.Prime).two_le hz
  rw [sub_pow_char_of_commute p ((Commute.one_right g.val).smul_right r),
    sub_eq_zero,smul_pow,one_pow] at hp
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime hc
  refine ⟨(r^p)^m,?_⟩
  have e := congrArg Units.val hm
  simpa [hp,smul_pow] using e.symm

theorem eigen_unique (A : Matrix (Fin 2) (Fin 2) K)
    (ha : ∀ r : K, A ≠ r • (1 : Matrix (Fin 2) (Fin 2) K))
    (v w : Fin 2 → K) (hv : v ≠ 0) (hw : w ≠ 0) (r : K)
    (h : A *ᵥ v = r • v) (h' : A *ᵥ w = r • w) :
    Projectivization.mk K v hv = Projectivization.mk K w hw := by
  let B := A - r • (1 : Matrix (Fin 2) (Fin 2) K)
  have hb : B ≠ 0 := sub_ne_zero.mpr (ha _)
  obtain ⟨i,j,hij⟩ : ∃ i j, B i j ≠ 0 := by
    by_contra! H
    exact hb (by ext a b; exact H a b)
  have hv' : B *ᵥ v = 0 := by unfold B; rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,h,sub_self]
  have hw' : B *ᵥ w = 0 := by unfold B; rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,h',sub_self]
  have ev := congrFun hv' i
  have ew := congrFun hw' i
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two] at ev ew
  have eq : v 0 * w 1 = v 1 * w 0 := by
    apply mul_left_cancel₀ hij
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl|rfl
    · linear_combination w 1 * ev - v 1 * ew
    · linear_combination v 0 * ew - w 0 * ev
  rw [Projectivization.mk_eq_mk_iff']
  by_cases ez : w 0 = 0
  · have hn : w 1 ≠ 0 := fun e => hw (by funext t; fin_cases t <;> assumption)
    refine ⟨v 1 / w 1,?_⟩
    funext t; fin_cases t <;> simp <;> field_simp; linear_combination -eq
  · refine ⟨v 0 / w 0,?_⟩
    funext t; fin_cases t <;> simp <;> field_simp; linear_combination eq

end SerreUniformitySiegelAndNonSplitCartan
