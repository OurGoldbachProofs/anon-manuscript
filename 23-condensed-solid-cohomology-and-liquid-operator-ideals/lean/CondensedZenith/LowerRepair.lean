import CondensedZenith.LowerScalar
import CondensedZenith.LowerDistance

/-! Correcting an error below the rank-three distance. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding mass
open Finset Matrix

def retention (E : Mat) := 1-(10/23)*mass E

lemma retained (E : Mat) (x : Vec) :
    retention E * lengthV x ≤ lengthV ((1-E*invZ) *ᵥ x) := by
  have testVec (i : I) : |(invZ *ᵥ x) i| ≤ (10/23)*lengthV x := by
    change |∑ j, invZ i j * x j| ≤ (10/23)*(∑ j, |x j|)
    rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (invSmall i j) (abs_nonneg _)
  let u := E *ᵥ (invZ *ᵥ x)
  have bound : lengthV u ≤ mass E * ((10/23)*lengthV x) := by
    unfold mass
    rw [Finset.sum_mul]
    refine sum_le_sum fun i _ => ?_
    change |∑ j, E i j * (invZ *ᵥ x) j| ≤ _
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (testVec j) (abs_nonneg (E i j)))
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec]
  have sub : lengthV x - lengthV u ≤ lengthV (x-u) := by
    unfold lengthV
    rw [← sum_sub_distrib]
    exact sum_le_sum fun _ _ => abs_sub_abs_le_abs_sub _ _
  unfold retention
  change _ ≤ lengthV (x-u)
  linarith only [bound,sub]

lemma invertible {E : Mat} (h : mass E < 23/10) :
    ∃ L : Mat, L*(Z-E) = Z ∧ (1-E*invZ)*L = 1 := by
  have hp : 0 < retention E := by unfold retention; linarith only [h]
  have hu : IsUnit (1-E*invZ) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y e
    have q := retained E (x-y)
    rw [Matrix.mulVec_sub,e,sub_self,show lengthV 0 = 0 by simp [lengthV]] at q
    have hq := nonpos_of_mul_nonpos_right q hp
    exact sub_eq_zero.mp (funext fun i => abs_nonpos_iff.mp ((length_coord _ i).trans hq))
  obtain ⟨L,hL⟩ := hu.exists_left_inv
  refine ⟨L,?_,mul_eq_one_comm.mp hL⟩
  have e : Z-E = (1-E*invZ)*Z := by
    rw [sub_mul,one_mul,Matrix.mul_assoc,mul_eq_one_comm.mp inverse,mul_one]
  rw [e,← Matrix.mul_assoc,hL,one_mul]

theorem threeDistance (x y : I → Vec) (hz : x 3 = 0) (E : Mat)
    (h : (∑ i, vecMulVec (x i) (y i)) = Z-E) : 23/10 ≤ mass E := by
  by_contra! bad
  obtain ⟨L,hL,_⟩ := invertible bad
  let X : Mat := Matrix.of (fun i j => x j i)
  let Y : Mat := Matrix.of y
  have e : X*Y = Z-E := by
    rw [← h]
    ext i j
    rw [Matrix.sum_apply]
    rfl
  have he : Y*invZ*L*X = 1 := by
    rw [← mul_eq_one_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,e,← mul_eq_one_comm,
      ← Matrix.mul_assoc L,hL,inverse]
  have hi := congrArg (fun M : Mat => M 3 3) he
  change (Y*invZ*L*X) 3 3 = (1:Mat) 3 3 at hi
  simp [Matrix.mul_apply,X,hz] at hi

lemma repairCost {x y : I → Vec} {E : Mat} (h : (∑ i, vecMulVec (x i) (y i)) = Z-E)
    (he : mass E < 23/10) :
    ∃ z : I → Vec, (∑ i, vecMulVec (z i) (y i)) = Z ∧
      root (retention E) * (∑ i, root (mass (vecMulVec (z i) (y i)))) ≤
      ∑ i, root (mass (vecMulVec (x i) (y i))) := by
  obtain ⟨L,hL,hR⟩ := invertible he
  refine ⟨fun i => L *ᵥ x i,?_,?_⟩
  · simp_rw [← Matrix.mul_vecMulVec,← Matrix.mul_sum,h,hL]
  have hp : 0 ≤ retention E := by unfold retention; linarith only [he]
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← root_mul hp (mass_nn _)]
  apply root_mono (mul_nonneg hp (mass_nn _))
  rw [mass_rank,mass_rank,← mul_assoc]
  have hn := retained E (L *ᵥ x i)
  rw [Matrix.mulVec_mulVec,hR,Matrix.one_mulVec] at hn
  exact mul_le_mul_of_nonneg_right hn (length_nn _)

lemma restore {E : Mat} {s t : ℝ} (ht : 0 ≤ t) (hb : t < 88/100)
    (hc : mass E ≤ t^3) (hs : s ≤ capRoot) :
    s-t ≤ root (retention E) * s := by
  have hp : 0 < retention E := by
    unfold retention
    linarith only [hc,pow_le_pow_left₀ ht hb.le 3]
  have hu : root (retention E) ≤ 1 := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
    rw [root_cube hp.le]
    unfold retention
    linarith only [mass_nn E]
  have hl : capRoot-t ≤ root (retention E) * capRoot := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
    rw [mul_pow,root_cube hp.le]
    have ht' : t^2 ≤ 88/100 * t := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hb.le ht
    have ht'' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hb.le 2) ht
    unfold retention capRoot
    linarith only [hc,ht,ht',ht'']
  linarith only [hl,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hs)]

end CondensedZenith.Anisotropic
