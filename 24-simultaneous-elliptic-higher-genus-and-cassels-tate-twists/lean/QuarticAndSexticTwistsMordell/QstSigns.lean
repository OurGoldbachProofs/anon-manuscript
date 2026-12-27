module
public import QuarticAndSexticTwistsMordell.QstInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

def signBit (b : Bool) : ℤ := if b then -1 else 1

def quarticTwo (e : ℕ) (u : ℤ) : ℤ :=
  let a := u % 16
  let b := u % 8
  signBit (! (match e % 4 with
    | 0 => a == 9 || a == 13
    | 1 => b == 1 || b == 3
    | 2 => a == 3 || a == 7
    | _ => b == 5 || b == 7))

def quarticOdd (p e : ℕ) : ℤ :=
  signBit (match e % 4 with
    | 0 => false
    | 2 => p % 4 == 3
    | _ => p % 8 == 5 || p % 8 == 7)

def sexticTwo (e : ℕ) (u : ℤ) : ℤ :=
  signBit (e % 6 == 0 || e % 6 == 2 || (u % 16) % 4 == 3)

def sexticThree (e : ℕ) (u : ℤ) : ℤ :=
  let a := (u % 27) % 9
  signBit (match e % 6 with
    | 0 => a == 5 || a == 7
    | 1 | 2 => a % 3 == 1
    | 3 => a == 2 || a == 4
    | _ => a % 3 == 2)

def sexticLarge (p e : ℕ) : ℤ :=
  signBit (match e % 6 with
    | 0 => false
    | 2 | 4 => p % 3 == 2
    | _ => p % 4 == 3)

def locUnit (a : ℤ) (p : ℕ) : ℤ := a / (p : ℤ) ^ a.natAbs.factorization p

def quarticSign (D : ℤ) : ℤ :=
  -quarticTwo (D.natAbs.factorization 2) (locUnit D 2) *
    ∏ p ∈ D.natAbs.primeFactors, if p = 2 then 1 else quarticOdd p (D.natAbs.factorization p)

def sexticSign (k : ℤ) : ℤ :=
  -sexticTwo (k.natAbs.factorization 2) (locUnit k 2) *
    sexticThree (k.natAbs.factorization 3) (locUnit k 3) *
    ∏ p ∈ k.natAbs.primeFactors, if p < 5 then 1 else sexticLarge p (k.natAbs.factorization p)

lemma signBit_sq (b : Bool) : signBit b ^ 2 = 1 := by cases b <;> decide

theorem quarticSign_sq (D : ℤ) : quarticSign D ^ 2 = 1 := by
  rw [quarticSign, mul_pow, neg_sq, quarticTwo, signBit_sq, one_mul, ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro p _
  split
  · simp
  · apply signBit_sq

theorem sexticSign_sq (k : ℤ) : sexticSign k ^ 2 = 1 := by
  rw [sexticSign, mul_pow, mul_pow, neg_sq, sexticTwo, sexticThree, signBit_sq,
      signBit_sq, one_mul, one_mul, ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro p _
  split
  · simp
  · apply signBit_sq

theorem small_free {n : ℕ} {a : ℤ} (ha : a ≠ 0) (h : a.natAbs < 2 ^ n) :
    PowerFree n a := by
  refine ⟨ha, fun p hp hd => ?_⟩
  have hh := Int.natAbs_le_of_dvd_ne_zero hd ha
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hh
  exact h.not_ge ((Nat.pow_le_pow_left hp.two_le _).trans hh)

theorem quartic_mod_wall :
    PowerFree 4 (-5) ∧ PowerFree 4 3 ∧
    (-5 : ℤ) % 4 = 3 % 4 ∧ (-5 : ℤ) % 8 = 3 % 8 ∧
    quarticSign (-5) = -1 ∧ quarticSign 3 = 1 := by
  refine ⟨small_free (by decide) (by decide), small_free (by decide) (by decide), ?_⟩
  decide +kernel

theorem sextic_mod_wall :
    PowerFree 6 (-13) ∧ PowerFree 6 14 ∧ PowerFree 6 (-9) ∧ PowerFree 6 3 ∧
    (-13 : ℤ) % 27 = 14 % 27 ∧ (-13 : ℤ) % 9 = 14 % 9 ∧
    (-9 : ℤ) % 12 = 3 % 12 ∧ sexticSign (-13) = -1 ∧ sexticSign 14 = 1 ∧
    sexticSign (-9) = 1 ∧ sexticSign 3 = -1 := by
  refine ⟨small_free (by decide) (by decide), small_free (by decide) (by decide),
    small_free (by decide) (by decide), small_free (by decide) (by decide), ?_⟩
  decide +kernel

end QuarticAndSexticTwistsMordell
