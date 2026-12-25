import TwistCompatibility.Elliptic.Redei.Labels

noncomputable section
namespace TwistCompatibility.Elliptic.Redei
open Matrix Module Submodule
variable {ι : Type} [Fintype ι]


def signed (l : Label) (q : ℕ) : ℤ := if l.val < 4 then q else -(q : ℤ)

def deltaOf (n : ℤ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 2 = 1 then -4 else if n % 8 = 2 then 8 else -8

theorem residue_signed {l : Label} {q : ℕ} (hq : q % 8 = qResidue l) :
    signed l q % 8 = (unit l : ℤ) := by
  unfold qResidue unit at hq
  unfold signed unit
  split <;> split at hq <;> omega

theorem delta_signed {l : Label} {q : ℕ} (D : ℤ) (hq : q % 8 = qResidue l) :
    delta (residue D) l = deltaOf (D * signed l q) := by
  have h₁ : ((residue D).val : ℤ) = D % 8 := by
    change ((D % 8).toNat : ℤ) = _
    omega
  have h₂ : ((residue D).val * unit l : ℕ) % 8 = (D * signed l q) % 8 := by
    rw [Int.mul_emod D, residue_signed hq, Int.natCast_mul, h₁]
  unfold delta deltaOf
  dsimp only
  split_ifs <;> first | rfl | omega

theorem symbol_minus {p : ℕ} (hp : Odd p) : symbol (-1) p = minus p := by
  rw [symbol,jacobiSym.at_neg_one hp,ZMod.χ₄_nat_eq_if_mod_four,minus]
  rw [Nat.odd_iff] at hp
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h|h <;> simp [hp,h]

theorem symbol_two {p : ℕ} (hp : Odd p) : symbol 2 p = two p := by
  rw [symbol,jacobiSym.at_two hp,ZMod.χ₈_nat_eq_if_mod_eight,two]
  rw [Nat.odd_iff] at hp
  rcases (show p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 by omega)
    with h|h|h|h <;> simp [hp,h]

theorem symbol_neg_two {p : ℕ} (hp : Odd p) :
    symbol (-2) p = minus p + two p := by
  rw [symbol,jacobiSym.at_neg_two hp,ZMod.χ₈'_nat_eq_if_mod_eight,two,minus]
  rw [Nat.odd_iff] at hp
  rcases (show p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 by omega)
    with h|h|h|h
  all_goals
    rw [← Nat.mod_mod_of_dvd p (by decide : 4 ∣ 8)]; simp [hp,h]
  decide

theorem atNew_eq (D : Fin 8) (l : Label) {q : ℕ} (ho : Odd q)
    (hq : q % 8 = qResidue l) (he : delta D l ≠ 1) :
    atNew (delta D l) (qResidue l) = symbol (delta D l) q := by
  have hm : minus (qResidue l) = minus q := by
    unfold minus
    rw [← hq,Nat.mod_mod_of_dvd q (by decide : 4 ∣ 8)]
  have ht : two (qResidue l) = two q := by simp [two,← hq]
  have hδ : delta D l = -4 ∨ delta D l = 8 ∨ delta D l = -8 := by
    simp only [delta] at he ⊢
    split_ifs <;> simp_all
  have mul (a : ℤ) : symbol (a*4) q = symbol a q := by
    simp [symbol,jacobiSym.mul_left,jacobiSym.at_four ho]
  rcases hδ with h|h|h
  · rw [h, show symbol (-4) q = symbol (-1) q by simpa using mul (-1), symbol_minus ho]
    simp [atNew,hm]
  · rw [h, show symbol 8 q = symbol 2 q from mul 2, symbol_two ho]
    simp [atNew,ht]
  · rw [h, show symbol (-8) q = symbol (-2) q by simpa using mul (-2), symbol_neg_two ho]
    simp [atNew,hm,ht]

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem sign_change (hp : p ≠ 2) (hn : p ≠ q) :
    symbol (-(q : ℤ)) p = minus p + symbol q p := by
  have h := (Nat.Prime.eq_two_or_odd (@Fact.out p.Prime _)).resolve_left hp
  have hu := legendreSym.eq_one_or_neg_one p (a := (q : ℤ))
    (by exact_mod_cast ZMod.prime_ne_zero p q hn)
  rw [symbol,symbol,← jacobiSym.legendreSym.to_jacobiSym,
    ← jacobiSym.legendreSym.to_jacobiSym,legendreSym.at_neg hp,minus]
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h₁|h₁
  · simp [ZMod.χ₄_nat_one_mod_four h₁,h₁]
  · rcases hu with hu|hu <;> simp [ZMod.χ₄_nat_three_mod_four h₁,h₁,hu]
    decide

theorem star_symbol (hp : p ≠ 2) (hq : q ≠ 2) (hn : p ≠ q) :
    symbol (star q) p = symbol q p + minus q * minus p := by
  have ho := (Nat.Prime.eq_two_or_odd (@Fact.out q.Prime _)).resolve_left hq
  rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with h|h
  · simp [star,h,minus]
  · rw [star,ite_eq_right (by omega),sign_change hp hn]
    simp [minus,h,add_comm]

theorem star_reciprocity (hp : p ≠ 2) (hq : q ≠ 2) :
    symbol (star p) q = symbol q p := by
  have hp' := (Nat.Prime.eq_two_or_odd (@Fact.out p.Prime _)).resolve_left hp
  have hq' := (Nat.Prime.eq_two_or_odd (@Fact.out q.Prime _)).resolve_left hq
  rw [symbol,symbol,← jacobiSym.legendreSym.to_jacobiSym,
    ← jacobiSym.legendreSym.to_jacobiSym,star]
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h|h
  · rw [ite_eq_left h,legendreSym.quadratic_reciprocity_one_mod_four h hq]
  rw [ite_eq_right (by omega : p % 4 ≠ 1),legendreSym.at_neg hq]
  rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with k|k
  · rw [ZMod.χ₄_nat_one_mod_four k,one_mul,legendreSym.quadratic_reciprocity_one_mod_four k hp]
  · rw [ZMod.χ₄_nat_three_mod_four k,legendreSym.quadratic_reciprocity_three_mod_four h k,
      neg_one_mul,neg_neg]

theorem row_reciprocity (l : Label) (hp : p ≠ 2) (hn : p ≠ q) :
    qRow l p (symbol (signed l q) p) = symbol q p := by
  unfold qRow signed negative
  split
  · simp
  · rw [sign_change hp hn,one_mul,add_right_comm,CharTwo.add_self_eq_zero,zero_add]

theorem column_reciprocity (l : Label) (hp : p ≠ 2) (hq : q ≠ 2) (hn : p ≠ q)
    (hr : q % 8 = qResidue l) :
    qCol l p (symbol (signed l q) p) = symbol (star q) p := by
  rw [qCol,row_reciprocity l hp hn,star_symbol hp hq hn]
  simp [minus,← hr,Nat.mod_mod_of_dvd q (by decide : 4 ∣ 8)]

end TwistCompatibility.Elliptic.Redei
