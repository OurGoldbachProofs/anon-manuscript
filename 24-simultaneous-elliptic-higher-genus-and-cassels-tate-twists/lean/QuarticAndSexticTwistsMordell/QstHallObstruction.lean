module

public import QuarticAndSexticTwistsMordell.QstInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

/-- A divisor congruent to three modulo four cannot see -1 as a square. -/
theorem hallNoNegativeSquare (n : ℕ) (hn : n % 4 = 3) :
    ¬ IsSquare (-1 : ZMod n) := by
  intro hs
  obtain ⟨u, v, huv⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hs
  have h : (u ^ 2 + v ^ 2) % 4 = 3 := huv ▸ hn
  rw [Nat.add_mod, Nat.pow_mod u, Nat.pow_mod v] at h
  have hu := Nat.mod_lt u (by decide : 0 < 4)
  have hv := Nat.mod_lt v (by decide : 0 < 4)
  interval_cases u % 4 <;> interval_cases v % 4 <;> contradiction

theorem hallNoDivisor (n : ℕ) (hn : n % 4 = 3) (y : ℤ) (m : ℕ) :
    ¬ (n : ℤ) ∣ y ^ 2 + ((2 : ℤ) ^ m) ^ 2 := by
  intro h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr h
  push_cast at hd
  have hu : IsUnit (2 : ZMod n) := by
    have hodd : Odd n := Nat.odd_iff.mpr (by omega)
    simpa using (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hodd)
  obtain ⟨z, hz⟩ := (hu.pow m).exists_right_inv
  apply hallNoNegativeSquare n hn
  refine ⟨(y : ZMod n) * z, ?_⟩
  calc
    (-1 : ZMod n) = -(((2 : ZMod n) ^ m * z) ^ 2) := by rw [hz, one_pow]
    _ = (y : ZMod n) * z * (y * z) := by
      rw [mul_pow, ← neg_mul, ← eq_neg_of_add_eq_zero_left hd]
      ring

theorem hallResidueFactor (x y a : ZMod 4) (ha : a = 1)
    (h : y ^ 2 = x ^ 3 - a ^ 3) : x ^ 2 + a * x + a ^ 2 = 3 := by
  subst a
  revert x y
  decide

/-- For a = 1 mod 4 the equation forces x = 1 mod 4. The second
factor of x³ - a³ is then 3 mod 4 and odd, so 2 is invertible there. -/
theorem hallNoIntegral (a : ℤ) (ha : a % 4 = 1) (m : ℕ) (x y : ℤ) :
    y ^ 2 ≠ x ^ 3 + (-(a ^ 3) - ((2 : ℤ) ^ (m + 1)) ^ 2) := by
  intro h
  have ha4 : (a : ZMod 4) = 1 := by
    rw [← ZMod.intCast_mod]
    norm_num [ha]
  have h4 := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at h4
  have hz : ((2 : ZMod 4) ^ (m + 1)) ^ 2 = 0 := by
    rw [pow_succ _ m, mul_pow, show (2 : ZMod 4) ^ 2 = 0 by decide, mul_zero]
  rw [hz, sub_zero, ← sub_eq_add_neg] at h4
  have hres := hallResidueFactor x y a ha4 h4
  let n := (x ^ 2 + a * x + a ^ 2).toNat
  have hn : (n : ℤ) = x ^ 2 + a * x + a ^ 2 :=
    Int.toNat_of_nonneg (by nlinarith [sq_nonneg (x + a), sq_nonneg x, sq_nonneg a])
  have he : (n : ZMod 4) = ((3 : ℕ) : ZMod 4) := by
    have heq := congrArg (Int.cast : ℤ → ZMod 4) hn
    push_cast at heq
    simpa using heq.trans hres
  have hm : n % 4 = 3 := (ZMod.natCast_eq_natCast_iff n 3 4).mp he
  apply hallNoDivisor n hm y (m + 1)
  refine ⟨x - a, ?_⟩
  rw [hn, h]
  ring

/-- Already the subfamily with m = 0 gives infinitely many distinct k. -/
theorem hallInfiniteFamily :
    Set.Infinite {k : ℤ | ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 + k} := by
  let f : ℕ → ℤ := fun i => -((4 * (i : ℤ) + 1) ^ 3) - ((2 : ℤ) ^ (0 + 1 : ℕ)) ^ 2
  have hinj : Function.Injective f := by
    intro i j hij
    have h3 : (4 * (i : ℤ) + 1) ^ 3 = (4 * (j : ℤ) + 1) ^ 3 := by
      unfold f at hij
      omega
    have he := (show Odd 3 by decide).strictMono_pow.injective h3
    omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro k ⟨i, rfl⟩ x y
  exact hallNoIntegral (4 * i + 1) (by omega) 0 x y

end QuarticAndSexticTwistsMordell

