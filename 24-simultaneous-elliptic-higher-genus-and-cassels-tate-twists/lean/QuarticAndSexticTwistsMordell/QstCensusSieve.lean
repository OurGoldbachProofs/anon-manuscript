module

public import QuarticAndSexticTwistsMordell.QstInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

/-- A finite conjunction evaluated on natural-number inputs. -/
def censusAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && censusAll f n

theorem censusAllSpec {f : ℕ → Bool} {m : ℕ} (h : censusAll f m = true)
    {i : ℕ} (hi : i < m) : f i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [censusAll, Bool.and_eq_true] at h
    by_cases e : i = m
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

/-- Double a block of m bits d times. Multiplication by 1 + 2^w
concatenates two copies of a w-bit block. -/
def censusExpand (m R : ℕ) : ℕ → ℕ
  | 0 => R
  | d + 1 => (2 ^ (m * 2 ^ d) + 1) * censusExpand m R d

theorem censusExpandLt {m R : ℕ} (hr : R < 2 ^ m) (d : ℕ) :
    censusExpand m R d < 2 ^ (m * 2 ^ d) := by
  induction d with
  | zero => simpa [censusExpand]
  | succ d ih =>
    rw [censusExpand, pow_succ (2 : ℕ) d, ← mul_assoc, pow_mul (2 : ℕ) (m * 2 ^ d) 2]
    nlinarith [Nat.succ_le_iff.mpr ih]

theorem censusExpandSpec {m R : ℕ} (hr : R < 2 ^ m) (d n : ℕ)
    (hn : n < m * 2 ^ d) : (censusExpand m R d).testBit n = R.testBit (n % m) := by
  induction d generalizing n with
  | zero =>
    have hn' : n < m := by simpa using hn
    rw [censusExpand, Nat.mod_eq_of_lt hn']
  | succ d ih =>
    rw [censusExpand, add_mul, one_mul, Nat.testBit_two_pow_mul_add _
      (censusExpandLt hr d)]
    split
    · exact ih n (by assumption)
    · rename_i h
      rw [pow_succ (2 : ℕ) d, ← mul_assoc] at hn
      rw [ih _ (by omega)]
      have he : (n - m * 2 ^ d) % m = n % m := by
        calc
          _ = (n - m * 2 ^ d + m * 2 ^ d) % m := (Nat.add_mul_mod_self_left _ _ _).symm
          _ = _ := by rw [Nat.sub_add_cancel (by omega)]
      rw [he]

/-- x = n + 2 and C = k + 8 keep all three cubics in ℕ. -/
def censusCubic (C n : ℕ) : ℕ :=
  n ^ 3 + 6 * n ^ 2 + 12 * n + C

/-- S contains the square residues, and R contains every admissible n. -/
def censusTest (C m S R : ℕ) : Bool :=
  censusAll (fun i => S.testBit (i ^ 2 % m) &&
    (!(S.testBit (censusCubic C i % m)) || R.testBit i)) m

theorem censusSieve {C n y : ℕ} (hn : n < 8191) (h : y ^ 2 = censusCubic C n)
    (m S R d : ℕ) (hb : 0 < m ∧ 8191 ≤ m * 2 ^ d ∧ R < 2 ^ m)
    (hc : censusTest C m S R = true) : (censusExpand m R d).testBit n = true := by
  have hy := (Bool.and_eq_true _ _ ▸ censusAllSpec hc (Nat.mod_lt y hb.1)).1
  have hx := (Bool.and_eq_true _ _ ▸ censusAllSpec hc (Nat.mod_lt n hb.1)).2
  have he : censusCubic C (n % m) % m = (y % m) ^ 2 % m := by
    rw [← Nat.pow_mod, h]
    have hm := Nat.mod_modEq n m
    exact (((hm.pow 3).add ((hm.pow 2).mul_left 6)).add (hm.mul_left 12)).add_right C
  rw [he, hy, Bool.not_true, Bool.false_or] at hx
  rw [censusExpandSpec hb.2.2 d n (hn.trans_le hb.2.1)]
  exact hx

end QuarticAndSexticTwistsMordell

