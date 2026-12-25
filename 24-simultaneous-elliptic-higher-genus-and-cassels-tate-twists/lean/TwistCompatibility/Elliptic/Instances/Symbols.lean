import TwistCompatibility.Elliptic.Instances.UnitRows
import TwistCompatibility.Elliptic.Instances.Old

noncomputable section
namespace TwistCompatibility.Elliptic.Descent

def sourceWord (q : ℕ) : List ℤ → ℕ
  | [] => 0
  | a :: srcs => symbolDigit a q + 2 * sourceWord q srcs

theorem digit_lt (a : ℤ) (p : ℕ) : symbolDigit a p < 2 := by
  unfold symbolDigit
  split <;> decide

theorem source_bit (q : ℕ) (xs : List ℤ) (i : ℕ) (hi : i < xs.length) :
    (sourceWord q xs).testBit i = decide (jacobiSym xs[i] q ≠ 1) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero =>
      rw [sourceWord,Nat.testBit_zero,List.getElem_cons_zero]
      unfold symbolDigit
      split <;> simp_all
    | succ i =>
      rw [Nat.testBit_succ,sourceWord,List.getElem_cons_succ]
      have hd : (symbolDigit a q + 2 * sourceWord q xs) / 2 = sourceWord q xs := by
        have := digit_lt a q
        omega
      rw [hd]
      exact ih _ _

theorem radix_xor {a b : ℕ} (n x y : ℕ) (ha : a < 2^n) (hb : b < 2^n) :
    (a + 2^n*x) ^^^ (b + 2^n*y) = (a ^^^ b) + 2^n*(x ^^^ y) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [add_comm a,add_comm b,add_comm (a ^^^ b),Nat.testBit_xor,Nat.testBit_two_pow_mul_add x ha,
    Nat.testBit_two_pow_mul_add y hb,Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow ha hb)]
  split <;> simp

theorem spread_xor (k x y : ℕ) : spread k (x ^^^ y) = spread k x ^^^ spread k y := by
  induction k generalizing x y with
  | zero => simp [spread]
  | succ k ih =>
    have hd : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
      simpa [Nat.shiftRight_eq_div_pow] using (Nat.shiftRight_xor_distrib (i := 1) (a := x) (b := y))
    rw [spread,spread,spread,hd,ih]
    have hm : (x ^^^ y) % 2 = (x%2) ^^^ (y%2) := Nat.xor_mod_two_pow (n := 1)
    rw [hm]
    exact (radix_xor 2 _ _ (by omega : x%2 < 2^2) (by omega : y%2 < 2^2)).symm

theorem digit_mul {a : ℤ} {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0)
    (hu : a.gcd q = 1) (hv : a.gcd r = 1) :
    symbolDigit a (q*r) = symbolDigit a q ^^^ symbolDigit a r := by
  unfold symbolDigit
  rw [jacobiSym.mul_right' a hq hr]
  rcases jacobiSym.eq_one_or_neg_one hu with h|h <;>
    rcases jacobiSym.eq_one_or_neg_one hv with g|g <;> rw [h,g] <;> decide

theorem source_mul {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0)
    (xs : List ℤ) (h : ∀ a ∈ xs, a.gcd q = 1 ∧ a.gcd r = 1) :
    sourceWord (q*r) xs = sourceWord q xs ^^^ sourceWord r xs := by
  induction xs with
  | nil => simp [sourceWord]
  | cons a xs ih =>
    obtain ⟨hu,hv⟩ := h a (by simp)
    rw [sourceWord,sourceWord,sourceWord, digit_mul hq hr hu hv,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    exact (radix_xor 1 _ _ (digit_lt a q) (digit_lt a r)).symm

theorem signed_reciprocity (d : ℤ) (hd : Odd d.natAbs) (p : ℕ) (hp : p % 4 = 1) :
    jacobiSym p d.natAbs = jacobiSym d p := by
  rw [jacobiSym.quadratic_reciprocity_one_mod_four hp hd]
  by_cases hn : d < 0
  · conv_rhs => rw [show d = -(d.natAbs : ℤ) by omega]
    rw [jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_one_mod_four hp,one_mul]
  · rw [show (d.natAbs : ℤ) = d by omega]

theorem source_odd (d : ℤ) (hd : Odd d.natAbs) (ps : List ℕ)
    (hp : ∀ p ∈ ps, p % 4 = 1) :
    sourceWord d.natAbs (ps.map Int.ofNat) = word d ps := by
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,sourceWord,word,ih (fun p h => hp p (List.mem_cons_of_mem _ h))]
    simp only [symbolDigit, Int.ofNat_eq_natCast,signed_reciprocity d hd x (hp x (by simp))]

theorem unsigned_correct {d : ℤ} (hd : Odd d.natAbs) :
    unsignedResidue (actualLabel d) = d.natAbs % 8 := by
  have hh := Nat.odd_iff.mp hd
  unfold unsignedResidue actualLabel
  split <;> simp only <;> split <;> omega

theorem old_word_eq (c : Curve) (d : ℤ) (hd : Odd d.natAbs) (hp : ∀ p ∈ c.ps, p % 4 = 1) :
    sourceWord d.natAbs (src c) = oldWord (actualLabel d) (word d c.ps) := by
  rw [src,sourceWord,sourceWord,source_odd d hd _ hp,oldWord,unsigned_correct hd,
    symbolDigit,symbolDigit,jacobiSym.at_neg_one hd,jacobiSym.at_two hd,
    ZMod.χ₄_nat_eq_if_mod_four,ZMod.χ₈_nat_eq_if_mod_eight,Nat.odd_iff.mp hd]
  simp only [one_ne_zero,↓reduceIte,beq_iff_eq,Bool.or_eq_true]
  split_ifs <;> first | rfl | contradiction | omega

end TwistCompatibility.Elliptic.Descent
