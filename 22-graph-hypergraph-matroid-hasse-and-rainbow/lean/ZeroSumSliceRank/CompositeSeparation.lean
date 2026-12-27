module
public import ZeroSumSliceRank.LiftedFamilies

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

theorem top_digit {p : ℕ} [Fact p.Prime] (r t : ℕ) :
    t.choose (p^r-1) % p = if p^r ∣ t+1 then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have hq := pow_pos hp.pos r
  have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    (jet_reduce r t (p^r-1) (by omega : p^r-1 < p^r))
  have ht := Nat.mod_lt t hq
  have e : p^r ∣ t+1 ↔ t % p^r = p^r-1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    by_cases h1 : p^r = 1
    · simp [h1]
    rw [Nat.mod_eq_of_lt (show 1 < p^r by omega)]
    by_cases ht' : t % p^r + 1 < p^r
    · rw [Nat.mod_eq_of_lt ht']
      exact iff_of_false (Nat.succ_ne_zero _) (by omega)
    rw [show t % p^r + 1 = p^r by omega, Nat.mod_self]
    omega
  rw [h]
  split
  next he => rw [e.mp he, Nat.choose_self, Nat.mod_eq_of_lt hp.one_lt]
  next he =>
    have := mt e.mpr he
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.zero_mod]

theorem composite_detector (a b t : ℕ) :
    6 ∣ twoCount (2^a-1) (3^b-1) t ↔ 2^a * 3^b ∣ t+1 := by
  have ha := top_digit (p := 2) a t
  have hb := top_digit (p := 3) b t
  have cop := Nat.coprime_pow_primes a b Nat.prime_two Nat.prime_three (by decide)
  have e : 2^a * 3^b ∣ t+1 ↔ 2^a ∣ t+1 ∧ 3^b ∣ t+1 :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
      fun h => cop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  rw [e]
  unfold twoCount
  have aux (x y : ℕ) : 6 ∣ 5 + (3*x+4*y) ↔ x%2 = 1 ∧ y%3 = 1 := by
    have u := Nat.mod_add_div x 2
    have v := Nat.mod_add_div y 3
    constructor
    · rintro ⟨z,hz⟩
      constructor <;> omega
    rintro ⟨hx,hy⟩
    exact ⟨2 + x/2 + 2*(y/3), by omega⟩
  rw [aux, ha, hb]
  split_ifs <;> simp_all

theorem composite_family {U : Type*} [DecidableEq U] (S : Finset U) (a b : ℕ) :
    LiftWitness S.card (2^a * 3^b - 1) (fun n => 6 ∣ n) (twoLift (2^a-1) (3^b-1) S) := by
  apply lift_witness S _ _ _ (twoCount (2^a-1) (3^b-1)) (two_size _ _) (two_inter _ _)
  intro t ht
  rw [composite_detector]
  have hp : 0 < 2^a * 3^b := by positivity
  constructor
  · intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  rintro rfl
  rw [Nat.sub_add_cancel hp]

theorem coarse_cost (n d : ℕ) (h : 0 < n) : capCost n d ≤ (d+1)*n^d := by
  unfold capCost
  have e := sum_le_sum (s := range (d+1)) (fun i hi => (Nat.choose_le_pow n i).trans
    (Nat.pow_le_pow_right h (Nat.le_of_lt_succ (mem_range.mp hi))))
  simpa using e

theorem two_comparison (n : ℕ)
    (h : 6*(5+(3*n^7+4*n^8))^5 < n.descFactorial 71 / Nat.factorial 71) :
    capCost (twoCount 7 8 n) 5 < n.choose 71 := by
  have aux : twoCount 7 8 n ≤ 5 + (3*n^7 + 4*n^8) :=
    Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))
      (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))) _
  have pos : 0 < twoCount 7 8 n := by unfold twoCount; exact Nat.add_pos_left (by decide) _
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact lt_of_le_of_lt ((coarse_cost _ _ pos).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aux _))) h

set_option maxRecDepth 2000 in
theorem six_excess :
    capCost (twoCount 7 8 1000000) 5 < Nat.choose 1000000 71 :=
  two_comparison 1000000 (by decide +kernel)

theorem six_instance :
    LiftWitness 1000000 71 (fun n => 6 ∣ n)
      (twoLift 7 8 (univ : Finset (Fin 1000000))) := by
  simpa only [card_univ, Fintype.card_fin, show 2^3 * 3^2 - 1 = (71 : ℕ) by decide,
    show 2^3-1 = (7 : ℕ) by decide, show 3^2-1 = (8 : ℕ) by decide] using composite_family (univ : Finset (Fin 1000000)) 3 2

theorem nine_instance :
    LiftWitness 1024 7 outsideThree (squareLift (univ : Finset (Fin 1024))) := by
  simpa only [card_univ, Fintype.card_fin] using nine_family (univ : Finset (Fin 1024))

end ZeroSumSliceRank
