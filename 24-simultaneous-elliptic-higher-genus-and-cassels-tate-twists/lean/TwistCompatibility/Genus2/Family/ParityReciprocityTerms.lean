import TwistCompatibility.Genus2.Family.ParityReciprocityColumns

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveH.Comparison
open TwistCompatibility.Elliptic
local notation "𝔹" => ZMod 2

def oddEntry (p j : ℕ) : 𝔹 :=
  if p = 0 ∨ p = 2 then 0 else column p j 0

theorem odd_other {p j : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hn : p ≠ j)
    (hg : (if j = 0 then (-1:ℤ) else j).gcd p = 1) :
    oddEntry p j = Redei.symbol (if j = 0 then -1 else j) p := by
  rw [oddEntry,ite_eq_right (by simp [hp.ne_zero,h2]),unit_column hp.ne_zero h2 hn]
  exact digit_symbol hg

theorem odd_negative {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    oddEntry p 0 = Redei.minus p := by
  rw [odd_other hp h2 hp.ne_zero (by simp)]
  exact Redei.symbol_minus (hp.odd_of_ne_two h2)

theorem odd_two {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    oddEntry p 2 = Redei.two p := by
  have he : (2:ℤ).gcd p = 1 := by
    rw [Int.gcd_eq_natAbs,Int.natAbs_natCast]
    exact (Nat.coprime_primes Nat.prime_two hp).mpr h2.symm
  rw [odd_other hp h2 h2 he]
  exact Redei.symbol_two (hp.odd_of_ne_two h2)

theorem odd_primes {p j : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hj : j.Prime) (hn : p ≠ j) :
    oddEntry p j = Redei.symbol j p := by
  have he : (j:ℤ).gcd p = 1 := by
    rw [Int.gcd_eq_natAbs,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (Nat.coprime_primes hj hp).mpr hn.symm
  rw [odd_other hp h2 hn (by rwa [ite_eq_right hj.ne_zero]),ite_eq_right hj.ne_zero]

theorem column_val {p : ℕ} (h0 : p ≠ 0) (h2 : p ≠ 2) (j : ℕ) :
    column p j 1 = if p = j then 1 else 0 := by
  by_cases h : p = j
  · simp only [column,digit,columnCode,ite_eq_right h0,ite_eq_right h2,ite_eq_left h]
    rfl
  rw [unit_column h0 h2 h,ite_eq_right h]
  rfl

theorem odd_self {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : oddEntry p p = 0 := by
  simp [oddEntry,column,digit,columnCode,hp.ne_zero,h2]

theorem odd_hilb (d : ℤ) {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (x y : Scalar) :
    hilb (signature d p) x y =
      x 0 * y 1 + x 1 * y 0 + Redei.minus p * x 1 * y 1 := by
  rw [← epsilon_prime d hp h2,signature,ite_eq_right hp.ne_zero,ite_eq_right h2]
  split_ifs <;> rfl

/-- The odd contributions are supported at the two generator primes.
The diagonal receives the sign of minus one exactly once. -/
theorem local_expansion (d : ℤ) {p : ℕ} (hp : p = 0 ∨ p.Prime) (i j : ℕ) :
    hilb (signature d p) (column p i) (column p j) =
      (if p = 0 then hilb (signature d 0) (column 0 i) (column 0 j) else 0) +
      (if p = 2 then hilb (signature d 2) (column 2 i) (column 2 j) else 0) +
      (if p = i then oddEntry i j else 0) + (if p = j then oddEntry j i else 0) +
      (if p = i then (if i = j then Redei.minus i else 0) else 0) := by
  rcases hp with rfl | hp
  · by_cases hi : 0 = i <;> by_cases hj : 0 = j <;> subst_vars <;> simp_all [oddEntry,Redei.minus]
  by_cases h2 : p = 2
  · subst p
    by_cases hi : 2 = i <;> by_cases hj : 2 = j <;> subst_vars <;> simp_all [oddEntry,Redei.minus]
  rw [odd_hilb d hp h2,column_val hp.ne_zero h2,column_val hp.ne_zero h2,
    ite_eq_right hp.ne_zero,ite_eq_right h2]
  by_cases hi : p = i
  · subst i
    by_cases hj : p = j
    · subst j
      simp [oddEntry,hp.ne_zero,h2]
    · simp [oddEntry,hp.ne_zero,h2,hj]
  by_cases hj : p = j
  · subst j
    simp [oddEntry,hp.ne_zero,h2,hi]
  simp [hi,hj]

end TwistCompatibility.Genus2.Curves.CurveH.Comparison
