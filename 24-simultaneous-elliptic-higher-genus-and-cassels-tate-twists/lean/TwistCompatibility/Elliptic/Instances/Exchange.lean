import TwistCompatibility.Elliptic.Instances.ReciprocityCheck
import TwistCompatibility.Elliptic.Instances.Reciprocal

noncomputable section
namespace TwistCompatibility.Elliptic.Descent

theorem odd_abs {d : ℤ} (hd : d%2 = 1) : Odd d.natAbs :=
  Nat.odd_iff.mpr (by omega)

theorem reciprocity_signed {d : ℤ} (hd : d%2 = 1) {p : ℕ} (hp : Odd p) :
    jacobiSym (p : ℤ) d.natAbs =
      if p%4 = 3 ∧ actualLabel d % 2 = 1 then -jacobiSym d p else jacobiSym d p := by
  rw [← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hp) (Nat.odd_iff.mp (odd_abs hd))]
  have hh := Nat.odd_iff.mp hp
  by_cases hn : d < 0
  · have he : jacobiSym d p = ZMod.χ₄ p * jacobiSym (d.natAbs : ℤ) p := by
      conv_lhs => rw [show d = -(d.natAbs : ℤ) by omega]
      exact jacobiSym.neg _ hp
    rw [he,ZMod.χ₄_nat_eq_if_mod_four,hh,actualLabel,ite_eq_left hn]
    split_ifs <;> first | contradiction | omega
  · rw [show (d.natAbs : ℤ) = d by omega,actualLabel,ite_eq_right hn]
    split_ifs <;> first | rfl | omega

theorem digit_exchange {d : ℤ} (hd : d%2 = 1) {p : ℕ} (hp : Odd p) (hu : d.gcd p = 1) :
    symbolDigit p d.natAbs = exchange (actualLabel d) p (symbolDigit d p) := by
  rw [symbolDigit,symbolDigit,reciprocity_signed hd hp]
  simp only [exchange,Bool.and_eq_true,beq_iff_eq]
  rcases jacobiSym.eq_one_or_neg_one hu with h|h <;> rw [h] <;> split <;> decide

theorem reverse_odd {d : ℤ} (hd : d%2 = 1) (ps : List ℕ)
    (h : ∀ p ∈ ps, Odd p ∧ d.gcd p = 1) :
    sourceWord d.natAbs (ps.map Int.ofNat) = reversedWord (actualLabel d) ps (word d ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp,hu⟩ := h p (by simp)
    have ht := digit_lt d p
    rw [List.map_cons,sourceWord,word,reversedWord,
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq)),Int.ofNat_eq_natCast,digit_exchange hd hp hu,
      show (symbolDigit d p + 2*word d ps)%2 = symbolDigit d p by omega,
      show (symbolDigit d p + 2*word d ps)/2 = word d ps by omega]

theorem corrected_word {c : Curve} {d : ℤ} (h : unitInput c d) :
    sourceWord d.natAbs (src c) =
      oldWord (actualLabel d) (reversedWord (actualLabel d) c.ps (word d c.ps)) := by
  have ho : ∀ p ∈ c.ps, Odd p ∧ d.gcd p = 1 := by
    intro p hp
    obtain ⟨hpr,hn,hu⟩ := h.2 p hp
    exact ⟨hpr.odd_of_ne_two hn,hu⟩
  have hd := odd_abs h.1
  rw [src,sourceWord,sourceWord,reverse_odd h.1 _ ho,oldWord,unsigned_correct hd,
    symbolDigit,symbolDigit,jacobiSym.at_neg_one hd,jacobiSym.at_two hd,
    ZMod.χ₄_nat_eq_if_mod_four,ZMod.χ₈_nat_eq_if_mod_eight,Nat.odd_iff.mp hd]
  simp only [one_ne_zero,↓reduceIte,beq_iff_eq,Bool.or_eq_true]
  split_ifs <;> first | rfl | contradiction | omega

end TwistCompatibility.Elliptic.Descent
