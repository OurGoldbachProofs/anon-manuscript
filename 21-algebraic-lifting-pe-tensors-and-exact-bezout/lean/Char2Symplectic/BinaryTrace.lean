import Char2Symplectic.Initial
import Char2Symplectic.EvenLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Curve
open Matrix Polynomial
abbrev Bit := ZMod 2
abbrev Three := Fin 3

theorem traceObstruction (T : Matrix Three Three Bit[X]) (ht : Tᵀ = T)
    (h0 : atPoint T 0 = 0) (h1 : atPoint T 1 = 1) :
    ¬ UniversalTest (RingHom.id Bit) 1 (fun M => Mᵀ = M) T := by
  intro h
  have hn : T.det ≠ 0 := by
    intro hz
    have he : (evalRingHom 1).mapMatrix T = 1 := h1
    have h' := congrArg (evalRingHom 1) hz
    rw [RingHom.map_det,he,det_one,map_zero] at h'
    exact one_ne_zero h'
  have adj (i : Three) : T.adjugate i i = T.det := by
    let u : Three → Bit := Pi.single i 1
    let M := vecMulVec u u
    have hm : Mᵀ = M := by ext a b; exact mul_comm _ _
    have hs : ∀ b, (M + RingHom.id Bit b • (1 : Matrix Three Three Bit)).det = 0 := by
      intro b
      have hb : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
      rcases hb b with rfl|rfl
      · simpa [M] using det_vecMulVec u u
      apply exists_mulVec_eq_zero_iff.mp
      refine ⟨u,by simp [u],?_⟩
      rw [add_mulVec,smul_mulVec,one_mulVec]
      change M *ᵥ u + (1 : Bit) • u = _
      rw [one_smul,show M = _ from rfl,vecMulVec_mulVec]
      simp [u]
      funext j; exact CharTwo.add_self_eq_zero _
    have H := h M hm hs
    have he : C.mapMatrix M = vecMulVec (Pi.single i 1) (Pi.single i 1) := by
      apply Matrix.ext
      intro a b
      by_cases ha : a = i <;> by_cases hb : b = i <;> simp [M,u,vecMulVec,ha,hb]
    unfold fails at H
    rw [he,add_comm,← one_smul Bit[X] (vecMulVec _ _),detOuter,ht,one_mul,
      mulVec_single_one,single_dotProduct,one_mul,Matrix.col_apply] at H
    exact (CharTwo.add_eq_zero.mp H).symm
  have eq (i : Three) : T i i = ∑ j, T i j ^ 2 := by
    let v := T i
    have hsym : T.adjugateᵀ = T.adjugate := by rw [adjugate_transpose,ht]
    have hh : T.adjugate *ᵥ v = Pi.single i T.det := by
      rw [← cramer_eq_adjugate_mulVec]
      exact (show T.cramer v = _ by simpa only [ht] using cramer_transpose_row_self T i)
    have hq : v ⬝ᵥ T.adjugate *ᵥ v = ∑ j, T.det * v j ^ 2 := by
      rw [dotProduct]
      change (∑ j, v j * (∑ k, T.adjugate j k * v k)) = _
      simp_rw [Finset.mul_sum]
      have hg (j : Three) : T.det * v j^2 =
          ∑ k, if j = k then T.det * v j^2 else 0 := by simp
      conv_rhs => arg 2; ext j; rw [hg j]
      apply sub_eq_zero.mp
      simp_rw [← Finset.sum_sub_distrib]
      apply cancelPairs
      · intro j k
        have e : T.adjugate k j = T.adjugate j k := congrArg (fun M => M j k) hsym
        rw [e]
        by_cases h : j = k
        · subst k; rfl
        rw [ite_eq_right h,ite_eq_right (Ne.symm h)]; ring
      · intro j
        rw [adj,ite_eq_left rfl]; ring
    rw [hh,dotProduct_single,← Finset.mul_sum,mul_comm] at hq
    exact mul_left_cancel₀ hn hq
  let t := T 0 0 + T 1 1 + T 2 2
  have he : t = t^2 := by
    have e (i j : Three) : T j i = T i j := congrArg (fun M => M i j) ht
    have e0 := eq 0
    have e1 := eq 1
    have e2 := eq 2
    simp only [Fin.sum_univ_three] at e0 e1 e2
    rw [e 0 1] at e1
    rw [e 0 2,e 1 2] at e2
    unfold t
    grind
  have hmul : t * (t-1) = 0 := by rw [mul_sub,mul_one,← sq,← he,sub_self]
  have ev (a : Bit) : t.eval a = atPoint T a 0 0 + atPoint T a 1 1 + atPoint T a 2 2 :=
    by simp [t,atPoint]
  rcases mul_eq_zero.mp hmul with hz|hz
  · have hh := ev 1
    rw [hz,eval_zero,h1] at hh
    revert hh; decide
  · have hh := ev 0
    rw [sub_eq_zero.mp hz,eval_one,h0] at hh
    revert hh; decide

end Char2Symplectic.Curve
