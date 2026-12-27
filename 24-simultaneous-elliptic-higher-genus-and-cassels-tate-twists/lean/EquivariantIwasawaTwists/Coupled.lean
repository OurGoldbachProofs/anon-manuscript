import EquivariantIwasawaTwists.Grid
import EquivariantIwasawaTwists.Pfaffian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EquivariantIwasawaTwists
namespace Laurent
noncomputable section
open Polynomial Matrix Finset

variable {K I J T : Type} [Field K] [Fintype I] [DecidableEq I]

/-- A cost of zero means no motion. Both alternating and symmetric
multiplicity spaces can occur, but their costs must be added. -/
def cost (M : Matrix I I K[X]) (d : ℕ) : Prop :=
  M = 0 ∨ (1 ≤ d ∧ ∃ u v, M = vecMulVec u v) ∨ (2 ≤ d ∧ thin M)

theorem section_poly (A M : Matrix I I K[X]) (d n : ℕ) (h : cost M d) :
    ∃ f : K[X], f.natDegree ≤ d ∧ ∀ z, read (A + C z • M).det n = f.eval z := by
  rcases h with rfl | ⟨h,u,v,rfl⟩ | ⟨h,⟨u,v,rfl⟩ | ⟨u,v,w,t,rfl⟩⟩
  · exact ⟨C (read A.det n),by simp,by simp⟩
  · refine ⟨(1-X)*C (read A.det n)+X*C (read (A+vecMulVec u v).det n),
      le_trans ?_ h,fun z => ?_⟩
    · compute_degree
    · rw [affine]; simp only [eval_add,eval_mul,eval_sub,eval_one,eval_X,eval_C]
  · refine ⟨(1-X)*C (read A.det n)+X*C (read (A+vecMulVec u v).det n),
      le_trans ?_ h,fun z => ?_⟩
    · compute_degree; decide
    · rw [affine]; simp only [eval_add,eval_mul,eval_sub,eval_one,eval_X,eval_C]
  · refine ⟨(1-X)^2*C (read A.det n) +
      X*(1-X)*C (read (A+vecMulVec u v).det n + read (A+vecMulVec w t).det n) +
      X^2*C (read (A+vecMulVec w t+vecMulVec u v).det n),le_trans ?_ h,fun z => ?_⟩
    · compute_degree
    · rw [quadratic]; simp only [eval_add,eval_mul,eval_pow,eval_sub,eval_one,eval_X,eval_C]

theorem shared [DecidableEq J] [Fintype T] {p : ℕ} [Fact p.Prime] [CharP K p]
    (F : T → (J → K) → K) (bound : T → J → ℕ) (s : Finset J)
    (low : ∀ i, ∑ t, bound t i < p)
    (sections : ∀ t z i, ∃ f : K[X], f.natDegree ≤ bound t i ∧
      ∀ a, F t (Function.update z i a) = f.eval a)
    (z : J → K) (good : ∀ t, F t z ≠ 0) :
    ∃ w, (∀ t, F t w ≠ 0) ∧ ∀ i ∈ s, ∃ a : ZMod p, w i = ZMod.castHom (dvd_refl p) K a := by
  let f := fun w => ∏ t, F t w
  have h : f z ≠ 0 := prod_ne_zero_iff.mpr fun t _ => good t
  have small (w : J → K) (i : J) :
      ∃ g : K[X], g.natDegree < p ∧ ∀ a, f (Function.update w i a) = g.eval a := by
    choose g hg eg using fun t => sections t w i
    refine ⟨∏ t, g t,lt_of_le_of_lt ((natDegree_prod_le _ _).trans
      (sum_le_sum fun t _ => hg t)) (low i),?_⟩
    intro a
    simp only [f,eval_prod,eg]
  obtain ⟨w,hw,u⟩ := grid f s z h small
  exact ⟨w,fun t => prod_ne_zero_iff.mp hw t (mem_univ t),u⟩

/-- Coefficient selection for a tuple with different block sizes. -/
theorem simultaneous [DecidableEq J] [Fintype T] {p : ℕ} [Fact p.Prime] [CharP K p]
    (size : T → ℕ)
    (M : (t : T) → (J → K) → Pfaffian.Mat (size t) K[X])
    (n : T → ℕ) (bound : T → J → ℕ) (s : Finset J)
    (low : ∀ i, ∑ t, bound t i < p)
    (moves : ∀ t z i, ∃ A D : Pfaffian.Mat (size t) K[X],
      cost D (bound t i) ∧ ∀ a, M t (Function.update z i a) = A + C a • D)
    (z : J → K) (good : ∀ t, read (M t z).det (n t) ≠ 0) :
    ∃ w, (∀ t, read (M t w).det (n t) ≠ 0) ∧
      ∀ i ∈ s, ∃ a : ZMod p, w i = ZMod.castHom (dvd_refl p) K a := by
  refine shared (fun t w => read (M t w).det (n t)) bound s low ?_ z good
  intro t u i
  obtain ⟨A,D,h,e⟩ := moves t u i
  obtain ⟨f,a,b⟩ := section_poly A D _ (n t) h
  exact ⟨f,a,fun x => by rw [e,b]⟩

theorem pfaffian_witness {m n : ℕ} (M : Pfaffian.Mat m K[X])
    {L : Type} [Field L] (j : K[X] →+* L) (inj : Function.Injective j)
    (odd : (2:L) ≠ 0) (sk : Mᵀ = -M) (nz : read M.det n ≠ 0) :
    Pfaffian.pf m (M.map j) ≠ 0 := by
  have h : (M.map j)ᵀ = -M.map j := by
    ext i k
    have e : M k i = -M i k := congrArg (fun N => N i k) sk
    simp [Matrix.map_apply,e]
  intro zero
  have a := Pfaffian.pf_sq odd m _ h
  rw [zero,zero_pow (by decide : 2 ≠ 0)] at a
  have e := inj ((j.map_det M).trans (a.symm.trans (map_zero j).symm))
  simp [coefficient,e] at nz

end
end Laurent
end EquivariantIwasawaTwists
