import TwistCompatibility.Elliptic.Padic.Hilbert
import TwistCompatibility.Elliptic.DyadicPadic.Classification
import TwistCompatibility.Elliptic.Redei.Arithmetic

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces

local notation "F" => ZMod 2

/-- The place at infinity uses the negative sign as its nontrivial class. -/
def signBit (a : ℤ) : F := if a < 0 then 1 else 0

def atOdd (p : ℕ) (a b : ℤ) : F :=
  if h : p.Prime ∧ p ≠ 2 then
    letI : Fact p.Prime := ⟨h.1⟩
    Odd.symbol (Odd.bit (-1 : ZMod p)) (Odd.cl (a : ℚ_[p])) (Odd.cl (b : ℚ_[p]))
  else 0

def atTwo (a b : ℤ) : F :=
  DyadicPadic.hilbert2 (DyadicPadic.cl2 a) (DyadicPadic.cl2 b)

def total (S : Finset ℕ) (a b : ℤ) : F :=
  signBit a * signBit b + atTwo a b + ∑ p ∈ S, atOdd p a b

variable {a b : ℤ} {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem atOdd_eq (hp : p ≠ 2) (a b : ℤ) :
    atOdd p a b =
      Odd.symbol (Odd.bit (-1 : ZMod p)) (Odd.cl (a : ℚ_[p])) (Odd.cl (b : ℚ_[p])) := by
  rw [atOdd,dite_eq_left ⟨Fact.out,hp⟩]

theorem cl_unit_int (ha : (a : ZMod p) ≠ 0) :
    Odd.cl (a : ℚ_[p]) = (0,Redei.symbol a p) := by
  have he := Odd.cl_unit (x := (a : ℤ_[p])) (by rwa [map_intCast])
  rw [PadicInt.coe_intCast,map_intCast] at he
  simp only [he,Odd.bit,Redei.symbol,← jacobiSym.legendreSym.to_jacobiSym,
    ← legendreSym.eq_one_iff p ha]
  rcases legendreSym.eq_one_or_neg_one p ha with h|h <;> simp [h]

theorem odd_unit_zero (ha : (a : ZMod p) ≠ 0) (hb : (b : ZMod p) ≠ 0) :
    atOdd p a b = 0 := by
  by_cases hp : p = 2
  · simp [atOdd,hp]
  rw [atOdd_eq hp,cl_unit_int ha,cl_unit_int hb]
  simp [Odd.symbol]

theorem unramified (p : ℕ) (ha : ¬p ∣ a.natAbs) (hb : ¬p ∣ b.natAbs) :
    atOdd p a b = 0 := by
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    exact odd_unit_zero (by rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd])
      (by rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd])
  simp [atOdd,hp]

theorem prime_unit (hp : p ≠ 2) (ha : (a : ZMod p) ≠ 0) :
    atOdd p p a = Redei.symbol a p := by
  rw [atOdd_eq hp,Int.cast_natCast,Odd.cl_prime,cl_unit_int ha]
  simp [Odd.symbol]

theorem prime_self (hp : p ≠ 2) : atOdd p p p = Redei.minus p := by
  have hh := cl_unit_int (a := -1) (p := p) (by simp)
  rw [Int.cast_neg,Int.cast_one,Odd.mn,Redei.symbol_minus
    ((Fact.out : p.Prime).odd_of_ne_two hp)] at hh
  rw [atOdd_eq hp,Int.cast_natCast,Odd.cl_prime]
  simpa [Odd.symbol] using (Prod.mk.inj hh).2

theorem sign_mul (ha : a ≠ 0) (hb : b ≠ 0) :
    signBit (a*b) = signBit a + signBit b := by
  simp only [signBit,mul_neg_iff]
  rcases lt_or_gt_of_ne ha with h|h <;> rcases lt_or_gt_of_ne hb with k|k <;>
    simp [h,k,h.not_gt,k.not_gt,CharTwo.add_self_eq_zero]

theorem total_symm (S : Finset ℕ) (a b : ℤ) : total S a b = total S b a := by
  rw [total,total,mul_comm,atTwo,atTwo,DyadicPadic.symm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold atOdd
  split
  · simp only [Odd.symbol]
    ring
  rfl

theorem total_mul (S : Finset ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (c : ℤ) :
    total S (a*b) c = total S a c + total S b c := by
  have h (i : ℕ) : atOdd i (a*b) c = atOdd i a c + atOdd i b c := by
    unfold atOdd
    split
    · rename_i hi
      let : Fact i.Prime := ⟨hi.1⟩
      simp only [Int.cast_mul,Odd.cl_mul (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr hb),
        Odd.symbol,Prod.fst_add,Prod.snd_add]
      ring
    simp
  simp only [total,sign_mul ha hb,atTwo,Int.cast_mul,
    DyadicPadic.cl_mul (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr hb),
    DyadicPadic.hilbert2,Prod.fst_add,Prod.snd_add,h,Finset.sum_add_distrib]
  ring

open DyadicPadic

theorem cl_two : cl2 (2 : ℚ_[2]) = (1,0,0) := by
  have h : Odd.angular (2 : ℚ_[2]) = 1 := by
    apply Subtype.ext
    change (2 : ℚ_[2]) / (↑(2:ℕ) : ℚ_[2]) ^ (2 : ℚ_[2]).valuation = 1
    have hv : (2 : ℚ_[2]).valuation = 1 := by simp
    rw [hv,zpow_one,Nat.cast_ofNat,div_self two_ne]
  have hv : (2 : ℚ_[2]).valuation = 1 := by simp
  rw [cl2,hv,Int.cast_one,h,map_one]
  rfl

theorem cl_odd (hp : p ≠ 2) :
    cl2 (p : ℚ_[2]) = (0,Redei.minus p,Redei.minus p + Redei.two p) := by
  have ho := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
  have h := cl_unit (a := (p : ℤ_[2])) (by
    rw [map_natCast,ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]
    exact ho)
  rw [PadicInt.coe_natCast,map_natCast] at h
  rw [h,bits,ZMod.val_natCast,Redei.minus,Redei.two,
    ← Nat.mod_mod_of_dvd p (by decide : 4 ∣ 8)]
  rcases (show p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7 by omega) with h|h|h|h <;>
    rw [h] <;> decide

theorem two_odd (hp : p ≠ 2) (hq : q ≠ 2) :
    atTwo p q = Redei.minus p * Redei.minus q := by
  simp [atTwo,cl_odd hp,cl_odd hq,hilbert2]

end TwistCompatibility.Elliptic.GlobalPlaces
