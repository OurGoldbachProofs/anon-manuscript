module
public import DualSmaleMeanValue.DsmReflection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

lemma removal (k n : ℕ) (w : ℂ) :
    (((k:ℂ)+1)+((n:ℂ)+1)+1)*block (k+1) (n+1) w =
    ((k:ℂ)+1)*block k (n+1) w + ((n:ℂ)+1)*block (k+1) n w := by
  let F := (1-X)^(k+1)*(1-C w*X)^(n+1)
  have e : derivative (X*F) =
      C (((k:ℂ)+1)+((n:ℂ)+1)+1)*F -
      (C ((k:ℂ)+1)*((1-X)^k*(1-C w*X)^(n+1)) +
       C ((n:ℂ)+1)*((1-X)^(k+1)*(1-C w*X)^n)) := by
    dsimp only [F]
    rw [derivative_mul,derivative_X,derivative_mul,derivative_pow,derivative_pow,
      map_sub,map_sub,derivative_one,derivative_X,derivative_C_mul,derivative_X,
      Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.cast_succ,Nat.cast_succ]
    simp only [map_add,map_one,pow_succ]
    ring
  have h := area_der (X*F)
  rw [e,map_sub,map_add area,area_scale,area_scale,area_scale] at h
  simp only [F,eval_mul,eval_pow,eval_sub,eval_X,eval_one,sub_self,
    zero_pow (Nat.succ_ne_zero _),zero_mul,one_mul,sub_zero] at h
  exact sub_eq_zero.mp h

def weightedBlock (k n : ℕ) (w : ℂ) := ((k:ℂ)+n+1)*block k n w

lemma removal_real (k n : ℕ) (w : ℂ) :
    (((k:ℝ)+1)+((n:ℝ)+1)) * ((weightedBlock (k+1) (n+1) w).re-1) =
    ((k:ℝ)+1)*((weightedBlock k (n+1) w).re-1) +
    ((n:ℝ)+1)*((weightedBlock (k+1) n w).re-1) := by
  have e : (((k:ℂ)+1)+((n:ℂ)+1)) * (weightedBlock (k+1) (n+1) w-1) =
      ((k:ℂ)+1)*(weightedBlock k (n+1) w-1) +
      ((n:ℂ)+1)*(weightedBlock (k+1) n w-1) := by
    unfold weightedBlock
    push_cast
    linear_combination (((k:ℂ)+1)+((n:ℂ)+1))*removal k n w
  simpa only [add_re,sub_re,mul_re,add_im,natCast_re,natCast_im,one_re,one_im,zero_add,
    zero_mul,sub_zero] using congrArg Complex.re e

theorem half_edge (k n : ℕ) (hn : 0 < n) (hk : n ≤ k+1)
    {w : ℂ} (hw : ‖w‖ = 1) (he : w ≠ 1) : 1 < (weightedBlock k n w).re := by
  induction k generalizing n with
  | zero =>
    have h : n = 1 := by omega
    subst n
    simpa [weightedBlock,one_add_one_eq_two] using central_edge 0 hw he
  | succ k ih =>
    induction n with
    | zero => omega
    | succ n ih' =>
      by_cases hc : n = k+1
      · subst n
        have eq : ((↑(k+1:ℕ):ℂ)+↑(k+1+1:ℕ)+1) = 2*((↑(k+1:ℕ):ℂ)+1) := by
          push_cast; ring
        rw [weightedBlock,eq]
        exact central_edge _ hw he
      have h1 := ih (n+1) (by omega) (by omega)
      have h2 : 1 ≤ (weightedBlock (k+1) n w).re := by
        by_cases e : n = 0
        · subst n
          rw [weightedBlock,block_zero,Nat.cast_zero,add_zero,
            mul_one_div,div_self (by exact_mod_cast Nat.succ_ne_zero (k+1)),one_re]
        exact (ih' (by omega) (by omega)).le
      apply sub_pos.mp
      apply pos_of_mul_pos_right _ (by positivity : 0 ≤ ((k:ℝ)+1)+((n:ℝ)+1))
      rw [removal_real]
      exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (sub_pos.mpr h1))
        (mul_nonneg (by positivity) (sub_nonneg.mpr h2))

lemma half_disk (k n : ℕ) (hn : 0 < n) (hk : n ≤ k+1)
    (w : ℂ) (hw : ‖w‖ ≤ 1) (he : w ≠ 1) : 1 < (weightedBlock k n w).re := by
  have hd : Differentiable ℂ (weightedBlock k n) := by
    obtain ⟨p,_,hp,_⟩ := diagonal 1 (-X) n (times area ((1-X)^k))
    have eq : weightedBlock k n = fun z => ((k:ℂ)+n+1)*p.eval z := by
      funext z
      rw [hp,times_apply,lin,mul_neg,← sub_eq_add_neg,weightedBlock,block]
    rw [eq]
    exact p.differentiable.const_mul _
  apply strict_disk _ hd (fun _ hz he' => half_edge k n hn hk hz he') _ w hw he
  have h := area_at_one (k+n)
  rw [Nat.cast_add,pow_add] at h
  rw [weightedBlock,block,map_one,one_mul,h,one_re]

/-- No restriction on the remaining critical points beyond minimality of the pivot. -/
theorem half_count {P : ℂ[X]} {d : ℕ} {z : ℂ}
    (h : Normal P d) (hd : 2 ≤ d) (hz : Crit P z)
    (hm : ∀ a : ℂ, Crit P a → ‖z‖ ≤ ‖a‖)
    (hk : (d-1)/2 ≤ rootMultiplicity z P.derivative) : Sharp P d := by
  let k := (d-1)/2
  let n := d-1-k
  have e : k+n+1 = d := by dsimp [n,k]; omega
  have hn : 0 < n := by dsimp [n,k]; omega
  have hc : n ≤ k+1 := by dsimp [n,k]; omega
  apply repeated_test h hd e hz hm hk
  intro w hw he
  have ht := (half_disk k n hn hc w hw he).trans_le (re_le_norm _)
  rw [← e,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  exact ht

#print axioms removal
#print axioms removal_real
#print axioms half_edge
#print axioms half_disk
#print axioms half_count

end DualSmaleMeanValue
