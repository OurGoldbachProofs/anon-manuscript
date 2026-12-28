import ZariskiCancellationCharZeroDimThree.ZczLSplitNorm
import ZariskiCancellationCharZeroDimThree.ZczLDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] [IsDomain A] [CharZero A]
variable {D : Derivation k A A}

/-- A motion that is simultaneously affine on N and a³b − N cannot
move a. This applies in particular to the split-norm specialization. -/
theorem lnd_joint_affine (hD : IsLND D) {a b N : A} (hb : b ≠ 0)
    (hN : D (D N) = 0) (hv : D (D (a ^ 3 * b - N)) = 0) : D a = 0 := by
  by_cases ha : a = 0
  · rw [ha, map_zero]
  rw [map_sub, map_sub, hN, sub_zero] at hv
  obtain ⟨i, hi⟩ := exists_lndOrder hD ha
  obtain ⟨j, hj⟩ := exists_lndOrder hD hb
  have hzero : i = 0 := by
    by_contra hn
    exact (lndOrder_product (lndOrder_power hi 3) hj).1
      (lnd_kill_later (n := 2) hv (by omega))
  subst i
  exact hi.2

/-- Setting the parameter equal to one permits an affine norm orbit,
but if the original v is affine as well both a and d must be fixed. -/
theorem split_joint_fixed (hD : IsLND D) {a b d : A} (hb : b ≠ 0)
    (hN : D (D (d ^ 2 + a ^ 2)) = 0)
    (hv : D (D (a ^ 3 * b - a ^ 2 - d ^ 2)) = 0) :
    D a = 0 ∧ D d = 0 := by
  rw [sub_sub, add_comm (a ^ 2)] at hv
  have hfa := lnd_joint_affine hD hb hN hv
  refine ⟨hfa, ?_⟩
  by_cases hd : d = 0
  · rw [hd, map_zero]
  have hfix : D (a ^ 2) = 0 := by rw [D.leibniz_pow, hfa, smul_zero, smul_zero]
  rw [map_add, hfix, add_zero] at hN
  obtain ⟨i, hi⟩ := exists_lndOrder hD hd
  have hzero : i = 0 := by
    by_contra hn
    exact (lndOrder_power hi 2).1 (lnd_kill_later (n := 2) hN (by omega))
  subst i
  exact hi.2

/-- The explicit split orbit above has cubic v. -/
theorem split_v_cubic {K : Type*} [Field K] {ι : K} (hι : ι ^ 2 = -1) :
    let a := Polynomial.C ι * Polynomial.X
    let d := (Polynomial.X : Polynomial K) + 1
    a ^ 3 * (-1) - a ^ 2 - d ^ 2 =
      Polynomial.C ι * Polynomial.X ^ 3 - (1 + 2 * Polynomial.X) := by
  have hi2 : Polynomial.C ι ^ 2 = -1 := by rw [← map_pow, hι, map_neg, map_one]
  dsimp
  rw [mul_pow, mul_pow, pow_succ (Polynomial.C ι) 2, hi2]
  ring

end ZariskiCancellationCharZeroDimThree
