module
public import CongruentNumbersAndThetaLifting.CongruentInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

open scoped Nat

theorem supersingular_count (p : ℕ) [Fact p.Prime] (hp : p%4=3) (n : ZMod p) :
    1 + ∑ x : ZMod p, {y : ZMod p | y^2 = x^3-n^2*x}.toFinset.card = p+1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  let f (x : ZMod p) := quadraticChar (ZMod p) (x^3-n^2*x)
  have hf (x : ZMod p) : f (-x) = -f x := by
    dsimp [f]
    rw [show (-x)^3-n^2*(-x)=(-1)*(x^3-n^2*x) by ring,map_mul,
      quadraticChar_neg_one hchar,ZMod.card,ZMod.χ₄_nat_three_mod_four hp,neg_one_mul]
  have hz : ∑ x, f x = 0 := by
    have e := Equiv.sum_comp (Equiv.neg (ZMod p)) f
    change ∑ x, f (-x) = ∑ x, f x at e
    simp_rw [hf,Finset.sum_neg_distrib] at e
    omega
  apply (Nat.cast_injective (R := ℤ))
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sum,Nat.cast_one]
  simp_rw [quadraticChar_card_sqrts hchar,Finset.sum_add_distrib]
  change 1+((∑ x, f x) + ∑ _ : ZMod p, (1:ℤ)) = _
  rw [hz]
  simp [ZMod.card,add_comm]

theorem reduction_primes (n : ℕ) :
    ∃ p q : ℕ, n < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p%4=3 ∧ q%4=3 ∧
      (p+1).gcd (q+1)=4 := by
  obtain ⟨p,hn,hp,he⟩ := Nat.forall_exists_prime_gt_and_modEq n
    (by decide : 12 ≠ 0) (by decide : Nat.Coprime 7 12)
  have h12 : p%12=7 := he
  have hp4 : 4 ∣ p+1 := by omega
  have hc : Nat.Coprime 3 (p+1) := (Nat.prime_three.coprime_iff_not_dvd).mpr (by omega)
  obtain ⟨q,hgt,hq,hqe⟩ := Nat.forall_exists_prime_gt_and_modEq p (by omega : p+1 ≠ 0) hc
  have hq4 : q%4=3 := hqe.of_dvd hp4
  refine ⟨p,q,hn,hgt,hp,hq,by omega,hq4,?_⟩
  rw [Nat.gcd_comm,(hqe.add_right 1).gcd_eq]
  exact Nat.gcd_eq_left hp4

theorem odd_part_vanishes {p q m : ℕ} (hg : (p+1).gcd (q+1)=4)
    (hm : Odd m) (hp : m ∣ p+1) (hq : m ∣ q+1) : m=1 := by
  have h := Nat.dvd_gcd hp hq
  rw [hg] at h
  have hle := Nat.le_of_dvd (by decide) h
  obtain ⟨k,hk⟩ := hm
  interval_cases m <;> omega

#print axioms supersingular_count
#print axioms reduction_primes
#print axioms odd_part_vanishes

end CongruentNumbersAndThetaLifting
