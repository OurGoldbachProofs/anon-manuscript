import GraphMatroidUltimateCore.CubeGroupDefs

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def spillSum (x a : K) (n : ℕ) : ℕ := (x.val+n*a.val)/p

theorem spillSum_eq (x a : K) (n : ℕ) :
    (x+n*a).val + p * spillSum x a n = x.val+n*a.val := by
  have e : x+n*a = ((x.val+n*a.val : ℕ) : K) := by simp
  rw [e,ZMod.val_natCast]
  exact Nat.mod_add_div _ _

theorem spillSum_step (x a : K) (n : ℕ) :
    (spillSum x a (n+1) : K) = spillSum x a n + spill (x+(n : K)*a) a := by
  have e : spillSum x a (n+1) = spillSum x a n + ((x+n*a).val + a.val)/p := by
    apply Nat.eq_of_mul_eq_mul_left (NeZero.pos p)
    rw [mul_add]
    have h := spillSum_eq x a n
    have j := spillSum_eq x a (n+1)
    have d := Nat.mod_add_div ((x+n*a).val+a.val) p
    rw [← ZMod.val_add] at d
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,Nat.succ_mul] at j
    omega
  rw [e,Nat.cast_add]
  rfl

theorem spillSum_last (x a : K) : (spillSum x a p : K) = a := by
  have h := spillSum_eq x a p
  rw [ZMod.natCast_self,zero_mul,add_zero] at h
  rw [Nat.eq_of_mul_eq_mul_left (NeZero.pos p) (Nat.add_left_cancel h),ZMod.natCast_zmod_val]

theorem cubeIterate (hp : 5 ≤ p) (v h l m u : K) (a : V K) (x : Point K) :
    (cubeStep v h l m u a)^[p] x = (x.1,x.2+v*a.2) := by
  let b := h*x.1.2+a.1
  let L := h*x.1.2^2/2+l*x.1.1+m*x.1.2+u
  let M := h*x.1.2*a.2+h*a.2^2/2+l*b+m*a.2
  let N := h*a.2^2+l*h*a.2
  have two := twoUnit (show 3 ≤ p by omega)
  have c2 (n : ℕ) : 2*(n.choose 2 : K) = (n:K)^2-n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_succ]
      linear_combination ih
  have form (n : ℕ) : (cubeStep v h l m u a)^[n] x =
      ((x.1.1+n*b+n.choose 2*h*a.2,x.1.2+n*a.2),
       x.2+n*L+n.choose 2*M+n.choose 3*N+v*spillSum x.1.2 a.2 n) := by
    induction n with
    | zero => simp [spillSum,Nat.div_eq_of_lt x.1.2.val_lt]
    | succ n ih =>
      rw [iterate_succ_apply',ih,spillSum_step]
      simp only [cubeStep,loc,skew,
        Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_succ]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · rw [Prod.fst_add]; unfold b; ring
      · rw [Prod.snd_add]; ring
      · dsimp [N,M,L,b]
        field_simp
        linear_combination -h*a.2^2 * c2 n
  have z (i : ℕ) (hi : 0 < i) (hi' : i < p) : (p.choose i : K) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ((Fact.out : p.Prime).dvd_choose_self hi.ne' hi')
  rw [form,z 2 (by decide) (by omega),z 3 (by decide) (by omega),spillSum_last]
  simp

end GraphMatroidUltimate
