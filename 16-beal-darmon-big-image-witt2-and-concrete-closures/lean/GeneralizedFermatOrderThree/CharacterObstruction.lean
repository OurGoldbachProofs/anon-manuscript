import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralizedFermatOrderThree

theorem symbolPowers {l : ℕ} [Fact l.Prime] (x : ℤ) (e : ℕ) :
    legendreSym l (x^e) = (legendreSym l x)^e :=
  map_pow (legendreSym.hom l) x e

theorem symbolParity {l : ℕ} [Fact l.Prime] {x : ℤ}
    (hx : (x : ZMod l) ≠ 0) (e : ℕ) :
    legendreSym l (x^e) = (legendreSym l x)^(e%2) := by
  have hs : (legendreSym l x)^2 = 1 := by
    rcases legendreSym.eq_one_or_neg_one l hx with h | h <;> rw [h] <;> norm_num
  rw [symbolPowers]
  calc
    _ = legendreSym l x ^ (e%2 + 2*(e/2)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, hs, one_pow, mul_one]

theorem localCharacter {a b c x y z : ℤ} {p q r l : ℕ} [Fact l.Prime]
    (hc : (l : ℤ) ∣ c) (hx : (x : ZMod l) ≠ 0) (hy : (y : ZMod l) ≠ 0)
    (h : a*x^p + b*y^q = c*z^r) :
    legendreSym l a * (legendreSym l x)^(p%2) =
    legendreSym l (-b) * (legendreSym l y)^(q%2) := by
  have eq : ((a*x^p : ℤ) : ZMod l) = (((-b)*y^q : ℤ) : ZMod l) := by
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr (hc.mul_right (z^r))
    rw [← h, Int.cast_add] at zero
    rw [neg_mul,Int.cast_neg]
    exact eq_neg_of_add_eq_zero_left zero
  rw [← symbolParity hx, ← symbolParity hy, ← legendreSym.mul, ← legendreSym.mul]
  unfold legendreSym
  rw [eq]

/-- Every one of the four parity pairs has a separating coefficient prime.
The bases can be arbitrary members of the specified local classes. -/
def separates (a b c x y : ℤ) : Prop :=
  ∀ i j : ℕ, i < 2 → j < 2 → ∃ l : ℕ, ∃ _pr : Fact l.Prime,
    (l : ℤ) ∣ c ∧ (x : ZMod l) ≠ 0 ∧ (y : ZMod l) ≠ 0 ∧
    legendreSym l a * legendreSym l x ^ i ≠ legendreSym l (-b) * legendreSym l y ^ j

theorem allExponentsLocal {a b c x y : ℤ} (sep : separates a b c x y)
    (z : ℤ) (p q r : ℕ) :
    a*x^p+b*y^q ≠ c*z^r := by
  intro eq
  obtain ⟨l,pr,hc,hx,hy,ne⟩ := sep (p%2) (q%2) (by omega) (by omega)
  let _inst : Fact l.Prime := pr
  exact ne (localCharacter hc hx hy eq)

theorem squareClassFamily {l : ℕ} [Fact l.Prime] (hl : l%4=3)
    {x y c : ℤ} (hc : (l : ℤ) ∣ c) (hx : legendreSym l x = 1)
    (hy : legendreSym l y = 1) (z : ℤ) (p q r : ℕ) :
    x^p+y^q ≠ c*z^r := by
  have neg : legendreSym l (-1) = -1 := by
    rw [legendreSym.eq_neg_one_iff, Int.cast_neg, Int.cast_one,
      ZMod.exists_sq_eq_neg_one_iff]
    exact not_not.mpr hl
  have sep : separates 1 1 c x y := by
    intro i j _ _
    refine ⟨l,inferInstance,hc,?_,?_,?_⟩
    · intro hzero
      have hz := (legendreSym.eq_zero_iff l x).mpr hzero
      rw [hx] at hz
      exact one_ne_zero hz
    · intro hzero
      have hz := (legendreSym.eq_zero_iff l y).mpr hzero
      rw [hy] at hz
      exact one_ne_zero hz
    · rw [legendreSym.at_one,neg,hx,hy,one_pow,one_pow]
      decide
  simpa only [one_mul] using allExponentsLocal sep z p q r

#print axioms symbolPowers
#print axioms symbolParity
#print axioms localCharacter
#print axioms allExponentsLocal
#print axioms squareClassFamily

end GeneralizedFermatOrderThree
