import Mathlib
import EffectivePCFAndArborealGalois.SquareClassCriterion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.SylvesterOrbit

export EffectivePCFAndArborealGalois.PreimageAction (quad)
export EffectivePCFAndArborealGalois.SquareClassCriterion (adjusted Full full_of_products)

def den : ℕ → ℕ
  | 0 => 4
  | n+1 => den n ^ 2

def num : ℕ → ℕ
  | 0 => 3
  | n+1 => num n ^ 2 + den n * (den n - num n)

theorem size (n : ℕ) : 0 < num n ∧ num n ≤ den n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [num, den]
    have h := Nat.sub_add_cancel ih.2
    constructor
    · exact Nat.add_pos_left (by have := ih.1; positivity) _
    · nlinarith [Nat.mul_le_mul_right (num n) ih.2]

theorem den_square (n : ℕ) : ∃ t : ℕ, den n = t^2 := by
  cases n with
  | zero => exact ⟨2, rfl⟩
  | succ n => exact ⟨den n, rfl⟩

theorem identity (n : ℕ) :
    num (n+1) + den n * num n = num n ^ 2 + den n ^ 2 := by
  rw [num, add_assoc, ← Nat.mul_add, Nat.sub_add_cancel (size n).2, sq (den n)]

theorem prime_den (n p : ℕ) (hp : p.Prime) (h : p ∣ den n) : p = 2 := by
  induction n with
  | zero =>
    exact ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow
      (show p ∣ 2^2 from h))).resolve_left hp.ne_one
  | succ n ih => exact ih (hp.dvd_of_dvd_pow (by rw [den] at h; exact h))

theorem parity (n : ℕ) : num n % 2 = 1 ∧ den n % 2 = 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [num, den, Nat.add_mod, Nat.mul_mod (den n), Nat.pow_mod, Nat.pow_mod (den n),
      ih.1, ih.2]
    norm_num

theorem prime_return (p i : ℕ) (hi : p ∣ num i) (j : ℕ) (hj : i < j) :
    (num j : ZMod p) = den j := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hi
  induction j, hj using Nat.le_induction with
  | base =>
    have h := congrArg (Nat.cast : ℕ → ZMod p) (identity i)
    simpa [den, hz] using h
  | succ j h ih =>
    have he := congrArg (Nat.cast : ℕ → ZMod p) (identity j)
    push_cast at he
    rw [den, Nat.cast_pow]
    rw [ih] at he
    linear_combination he

theorem pairwise (i j : ℕ) (hj : i < j) : (num i).Coprime (num j) := by
  apply Nat.coprime_of_dvd
  intro p hp hi hjp
  have h := prime_return p i hi j hj
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hjp] at h
  have he := prime_den j p hp ((ZMod.natCast_eq_zero_iff _ _).mp h.symm)
  subst p
  have := (parity i).1
  omega

theorem residue (n : ℕ) : (num n : ZMod 5) = 2 ∨ (num n : ZMod 5) = 3 := by
  cases n with
  | zero => decide
  | succ n =>
    have h : ((num (n+1) : ZMod 5) = 2 ∨ (num (n+1) : ZMod 5) = 3) ∧
        (den (n+1) : ZMod 5) = 1 := by
      induction n with
      | zero => decide
      | succ n ih =>
        have e := congrArg (Nat.cast : ℕ → ZMod 5) (identity (n+1))
        push_cast at e
        rw [ih.2] at e
        refine ⟨?_, by rw [den, Nat.cast_pow, ih.2, one_pow]⟩
        revert e
        generalize (num (n+1) : ZMod 5) = x at *
        generalize (num (n+1+1) : ZMod 5) = y
        have ha := ih.1
        revert ha
        exact (by decide : ∀ x y : ZMod 5, x = 2 ∨ x = 3 → y+1*x=x^2+1^2 →
          y = 2 ∨ y = 3) x y
    exact h.1

theorem product_test (s : Finset ℕ) (hne : s.Nonempty) :
    ¬IsSquare (∏ i ∈ s, num i) := by
  let i := s.min' hne
  have hi : i ∈ s := s.min'_mem hne
  have hc : (num i).Coprime (∏ j ∈ s.erase i, num j) := by
    apply Nat.Coprime.prod_right
    intro j hj
    obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hj
    exact pairwise _ _ (lt_of_le_of_ne (s.min'_le j hm) (Ne.symm hn))
  rw [← Finset.mul_prod_erase s num hi]
  rintro ⟨u,hu⟩
  rw [← sq] at hu
  have hg : IsUnit (gcd (num i) (∏ j ∈ s.erase i, num j)) := by
    change IsUnit (Nat.gcd _ _)
    rw [hc.gcd_eq_one]
    exact isUnit_one
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow hg hu
  have hr := residue i
  rw [hv, Nat.cast_pow] at hr
  exact (by decide : ∀ x : ZMod 5, ¬(x^2 = 2 ∨ x^2 = 3)) v hr

theorem value (n : ℕ) :
    (quad (1/2 : ℚ) (3/4))^[n] (3/4) * den n = num n := by
  induction n with
  | zero => norm_num [den, num]
  | succ n ih =>
    have e := congrArg (Nat.cast : ℕ → ℚ) (identity n)
    push_cast at e
    rw [Function.iterate_succ_apply', den, Nat.cast_pow]
    generalize (quad (1/2 : ℚ) (3/4))^[n] (3/4) = x at *
    unfold quad
    linear_combination ((x*(den n : ℚ) + num n) - den n) * ih - e

theorem adjusted_num (n : ℕ) :
    |adjusted (1/2) (3/4) 0 n| * den n = (num n : ℚ) := by
  cases n with
  | zero => norm_num [adjusted, num, den]
  | succ n =>
    rw [adjusted, sub_zero, ← abs_of_nonneg (show 0 ≤ (den (n+1) : ℚ) by positivity),
      ← abs_mul, value, abs_of_nonneg (by positivity)]

theorem odoni : Full (1/2) (3/4) 0 := by
  apply full_of_products
  intro s hs he
  apply product_test s hs
  rw [← Rat.isSquare_natCast_iff, Nat.cast_prod]
  simp_rw [← adjusted_num]
  rw [Finset.prod_mul_distrib, ← Finset.abs_prod]
  apply IsSquare.mul
  · obtain ⟨x,hx⟩ := he
    rw [hx, abs_mul]
    exact ⟨_, rfl⟩
  · choose t ht using den_square
    simp_rw [ht, Nat.cast_pow]
    rw [Finset.prod_pow, sq]
    exact ⟨_,rfl⟩

theorem polynomial (x : ℚ) : quad (1/2) (3/4) x = x^2-x+1 := by
  unfold quad
  ring

end EffectivePCFAndArborealGalois.SylvesterOrbit

#print axioms EffectivePCFAndArborealGalois.SylvesterOrbit.size
#print axioms EffectivePCFAndArborealGalois.SylvesterOrbit.den_square
#print axioms EffectivePCFAndArborealGalois.SylvesterOrbit.identity
#print axioms EffectivePCFAndArborealGalois.SylvesterOrbit.prime_den
#print axioms EffectivePCFAndArborealGalois.SylvesterOrbit.parity
#print axioms EffectivePCFAndArborealGalois.SylvesterOrbit.prime_return
#print axioms EffectivePCFAndArborealGalois.SylvesterOrbit.pairwise
#print axioms EffectivePCFAndArborealGalois.SylvesterOrbit.residue
#print axioms EffectivePCFAndArborealGalois.SylvesterOrbit.product_test
#print axioms EffectivePCFAndArborealGalois.SylvesterOrbit.value
#print axioms EffectivePCFAndArborealGalois.SylvesterOrbit.adjusted_num
#print axioms EffectivePCFAndArborealGalois.SylvesterOrbit.odoni
#print axioms EffectivePCFAndArborealGalois.SylvesterOrbit.polynomial
