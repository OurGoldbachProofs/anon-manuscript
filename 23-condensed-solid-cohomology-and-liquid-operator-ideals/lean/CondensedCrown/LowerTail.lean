import CondensedCrown.LowerTransport

noncomputable section
open Finset Matrix CondensedZenith.Anisotropic CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding mass
namespace CondensedCrown.Tuned

variable {w : Vec} (hw : ∀ i, wt i ≤ w i)
include hw

lemma rank_gap (a b c x y z : Vec) : 23/10 ≤
    mass (reweight w - vecMulVec a x - vecMulVec b y - vecMulVec c z) := by
  apply le_trans _ (down_contract hw _)
  apply threeDistance ![undo w a, undo w b, undo w c,0] ![undo w x,undo w y,undo w z,0] rfl
  rw [← down_base hw,Fin.sum_univ_four]
  change vecMulVec (undo w a) (undo w x) + vecMulVec (undo w b) (undo w y)
    + vecMulVec (undo w c) (undo w z) + vecMulVec (0:Vec) (0:Vec) = _
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,vecMulVec_apply,down,of_apply,undo,Pi.zero_apply]
  ring

/-- A correction bound valid on the entire upper orthant of weights. -/
lemma resolvent (E : Mat) (hm : mass E < 23/10) :
    ∃ L : Mat, L * (reweight w - E) = reweight w ∧
      ∀ x : Vec, retention E * lengthV (L *ᵥ x) ≤ lengthV x := by
  let D := 1 - E * inv w
  have hi (x : Vec) (j : I) : |(inv w *ᵥ x) j| ≤ 10/23 * lengthV x := by
    unfold lengthV
    rw [Finset.mul_sum]
    change |∑ i, inv w j i * x i| ≤ _
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)

    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (entry_bound hw j k) (abs_nonneg _)
  have bound (x : Vec) : retention E * lengthV x ≤ lengthV (D *ᵥ x) := by
    have ha : lengthV (E *ᵥ (inv w *ᵥ x)) ≤ mass E * (10/23 * lengthV x) := by
      rw [mass,Finset.sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [Finset.sum_mul]
      change |∑ j, E i j * (inv w *ᵥ x) j| ≤ _
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)

      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hi _ j) (abs_nonneg _)
    have hb : lengthV x - lengthV (E *ᵥ (inv w *ᵥ x)) ≤ lengthV (D *ᵥ x) := by
      simp only [D,Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,lengthV,
        ← sum_sub_distrib]
      exact sum_le_sum fun i _ => abs_sub_abs_le_abs_sub ..
    unfold retention
    linarith only [ha,hb]
  have hd : IsUnit D := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y e
    have hz := bound (x-y)
    rw [Matrix.mulVec_sub,e,sub_self,show lengthV 0 = 0 by simp [lengthV]] at hz
    have hu := nonpos_of_mul_nonpos_right hz (by unfold retention; linarith only [hm])
    exact sub_eq_zero.mp (funext fun i => abs_nonpos_iff.mp ((length_coord _ i).trans hu))
  obtain ⟨L,hl⟩ := hd.exists_left_inv
  refine ⟨L,?_,fun x => ?_⟩
  · have h : D * reweight w = reweight w - E := by
      rw [show D = 1 - E * inv w from rfl,sub_mul,one_mul,Matrix.mul_assoc,
        mul_eq_one_comm.mp (inv_eq hw),mul_one]
    rw [← h,← Matrix.mul_assoc,hl,one_mul]
  simpa only [Matrix.mulVec_mulVec,mul_eq_one_comm.mp hl,Matrix.one_mulVec] using bound (L *ᵥ x)

end CondensedCrown.Tuned
