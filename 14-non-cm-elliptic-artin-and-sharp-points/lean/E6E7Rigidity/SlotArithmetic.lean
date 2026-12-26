import NetHalves
import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

namespace SlotArithmetic
open NetHalves

def digits (u n : ℕ) := ((1 <<< (u*n))-1)/((1 <<< u)-1)
def slot (u p i : ℕ) := (p >>> (u*i)) % 2^u
def clean (u p : ℕ) := ∀ i, slot u p i < 2^(u-1)

theorem tile (u n : ℕ) (hu : 0 < u) :
    digits u n = ∑ i ∈ Finset.range n, (2^u:ℕ)^i := by
  unfold digits
  simp only [Nat.shiftLeft_eq,one_mul,pow_mul]
  have h : 1 < (2:ℕ)^u := one_lt_pow₀ (by norm_num) hu.ne'
  rw [← geom_sum_mul_of_one_le h.le n,Nat.mul_div_cancel _ (by omega)]

theorem digit (u n q i : ℕ) (hu : 0 < u) (hq : q < 2^u) :
    slot u (digits u n*q) i = if i < n then q else 0 := by
  induction n generalizing i with
  | zero => simp [digits,slot]
  | succ n ih =>
    have e : digits u (n+1)*q = q + 2^u*(digits u n*q) := by
      rw [tile _ _ hu,tile _ _ hu,Finset.sum_range_succ',pow_zero]
      simp only [pow_succ,← Finset.sum_mul]
      ring
    rw [e]
    cases i with
    | zero => simp [slot,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hq]
    | succ i =>
      rw [slot,Nat.mul_succ,add_comm (u*i),Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ u,
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hq,zero_add]
      simpa only [Nat.succ_lt_succ_iff,slot] using ih i

theorem bit (u p i j : ℕ) (h : j < u) : (slot u p i).testBit j = p.testBit (u*i+j) := by
  simp [slot,Nat.testBit_mod_two_pow,h,Nat.testBit_shiftRight]

theorem test (u n p i : ℕ) (hu : 2 ≤ u) (hi : i < n)
    (h : p &&& (digits u n <<< (u-2)) = digits u n <<< (u-2)) :
    2^(u-2) ≤ slot u p i := by
  rw [Nat.shiftLeft_eq] at h
  have ht : (digits u n*2^(u-2)).testBit (u*i+(u-2)) = true := by
    rw [← bit _ _ _ _ (by omega),digit _ _ _ _ (by omega)
      (Nat.pow_lt_pow_right (by decide) (by omega)),ite_eq_left hi,Nat.testBit_two_pow]
    simp
  have hx := congrArg (fun z : ℕ => z.testBit (u*i+(u-2))) h
  simp only [Nat.testBit_and,ht,Bool.and_true] at hx
  rw [← bit _ _ _ _ (by omega)] at hx
  exact le_of_not_gt fun k => by rw [Nat.testBit_lt_two_pow k] at hx; contradiction

theorem align (u p i s : ℕ) : slot u (p >>> (u*s)) i = slot u p (i+s) := by
  simp only [slot,← Nat.shiftRight_add,Nat.mul_add,add_comm (u*i)]

theorem maskAnd (u p q i : ℕ) : slot u (p &&& q) i = slot u p i &&& slot u q i := by
  rw [slot,slot,slot,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem maskOr (u p q i : ℕ) : slot u (p ||| q) i = slot u p i ||| slot u q i := by
  rw [slot,slot,slot,Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]

theorem shift (u p i s : ℕ) : slot u (p <<< (u*s)) (i+s) = slot u p i := by
  simp only [slot,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mul_add,pow_add]
  rw [mul_comm p,mul_comm (2^(u*i)),Nat.mul_div_mul_left _ _ (by positivity)]

theorem cleanShift (u p s : ℕ) (hp : clean u p) : clean u (p <<< (u*s)) := by
  intro i
  rcases le_or_gt s i with h|h
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm s,shift]; exact hp i
  · obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le h
    rw [e]
    have he : u*(i+1+t) = u*i+(u+u*t) := by ring
    simp only [slot,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,he,pow_add]
    rw [mul_left_comm, Nat.mul_div_cancel_left _ (by positivity), mul_left_comm,Nat.mul_mod_right]
    exact pow_pos (by decide) _

theorem cleanAnd (u p q : ℕ) (hp : clean u p) : clean u (p &&& q) :=
  fun i => by rw [maskAnd]; exact lt_of_le_of_lt Nat.and_le_left (hp i)

theorem cleanOr (u p q : ℕ) (hp : clean u p) (hq : clean u q) : clean u (p ||| q) :=
  fun i => by rw [maskOr]; exact Nat.or_lt_two_pow (hp i) (hq i)

def keep (u n : ℕ) := digits u n * (2^(u-1)-1)

theorem keepSlot (u n i : ℕ) (hu : 0 < u) :
    slot u (keep u n) i = if i < n then 2^(u-1)-1 else 0 :=
  digit _ _ _ _ hu ((Nat.sub_le ..).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))

theorem cleanStep (u n p w : ℕ) (hu : 0 < u) : clean u (step w (keep u n) p) := by
  intro i
  rw [step,maskAnd]
  apply lt_of_le_of_lt Nat.and_le_right
  rw [keepSlot _ _ _ hu]
  have h : 0 < (2:ℕ)^(u-1) := by positivity
  split <;> omega

theorem low (u n p : ℕ) (hu : 0 < u) (hp : clean u p) :
    2*(p%2^(u*n)) < 2^(u*n) := by
  cases n with
  | zero => simp [Nat.mod_one]
  | succ n =>
    have h := hp n
    rw [slot,Nat.shiftRight_eq_div_pow,← Nat.mod_mul_right_div_self] at h
    rw [Nat.mul_succ,pow_add]
    have g := (Nat.div_lt_iff_lt_mul (show 0 < 2^(u*n) by positivity)).mp h
    calc
      _ < 2*(2^(u-1)*2^(u*n)) := Nat.mul_lt_mul_of_pos_left g (by decide)
      _ = _ := by rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hu,mul_comm]

theorem half (u p q i : ℕ) (hu : 0 < u) (hp : clean u p) (hq : clean u q) :
    (slot u p i + slot u q i)/2 = ((p+q) / 2^(u*i) / 2) % 2^(u-1) := by
  have h := hp i
  have g := hq i
  simp only [slot,Nat.shiftRight_eq_div_pow] at h g ⊢
  have he : ¬ 2^(u*i) ≤ p % 2^(u*i) + q % 2^(u*i) := by
    have := low u i p hu hp
    have := low u i q hu hq
    omega
  have e : 2^u = 2^(u-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hu]
  rw [← Nat.mod_mul_right_div_self ((p+q)/2^(u*i)) 2 (2^(u-1)),← pow_succ',
    Nat.sub_add_cancel hu,Nat.add_div (a:=p) (b:=q) (c:=2^(u*i)) (by positivity),ite_eq_right he,add_zero,
    Nat.add_mod (p / _) (q / _)]
  rw [Nat.mod_eq_of_lt (show p / 2^(u*i) % 2^u + q / 2^(u*i) % 2^u < 2^u by omega)]

theorem average (u n p s i : ℕ) (hu : 0 < u) (hp : clean u p) (hi : i < n) :
    (slot u p i + slot u p (i+s))/2 = slot u (step (u*s) (keep u n) p) i := by
  have hq : clean u (p >>> (u*s)) := fun j => by rw [align]; exact hp _
  rw [← align,step,maskAnd,keepSlot _ _ _ hu,ite_eq_left hi,
    Nat.and_two_pow_sub_one_eq_mod]
  have h : 2^u = 2 * 2^(u-1) := by rw [← pow_succ',Nat.sub_add_cancel hu]
  conv_rhs => rw [slot,h,Nat.mod_mul_left_mod,← Nat.shiftRight_add,add_comm 1,Nat.shiftRight_add]; simp only [Nat.shiftRight_eq_div_pow,pow_one]
  simpa only [Nat.shiftRight_eq_div_pow] using half _ _ _ i hu hp hq

end SlotArithmetic

#print axioms SlotArithmetic.tile
#print axioms SlotArithmetic.digit
#print axioms SlotArithmetic.bit
#print axioms SlotArithmetic.test
#print axioms SlotArithmetic.align
#print axioms SlotArithmetic.maskAnd
#print axioms SlotArithmetic.maskOr
#print axioms SlotArithmetic.shift
#print axioms SlotArithmetic.cleanShift
#print axioms SlotArithmetic.cleanAnd
#print axioms SlotArithmetic.cleanOr
#print axioms SlotArithmetic.keepSlot
#print axioms SlotArithmetic.cleanStep
#print axioms SlotArithmetic.low
#print axioms SlotArithmetic.half
#print axioms SlotArithmetic.average
