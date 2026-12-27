import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonAbelianChebotarevPrimes.CyclotomicCounts

noncomputable def density (c g b φ : ℝ) (matchClass : Bool) : ℝ :=
  if matchClass then c * b / (g * φ) else 0

theorem fibreCard (c g b φ total : ℝ) (hg : 0 < g) (hp : 0 < φ) (hb : 0 < b)
    (count : total * b = g * φ) (e : Bool) :
    density c g b φ e = (if e then c else 0) / total := by
  have ht : 0 < total := pos_of_mul_pos_left (count.symm ▸ mul_pos hg hp) hb.le
  cases e
  · simp [density]
  · simp only [density, ite_true]
    rw [div_eq_div_iff (mul_pos hg hp).ne' ht.ne']
    rw [← count]
    ring

theorem invisible (c g b φ : ℝ) : density c g b φ false = 0 := rfl

theorem ordinaryShare (c g b φ : ℝ) (hg : 0 < g) (hp : 0 < φ) :
    density c g b φ true * φ = b * c / g := by
  simp only [density, ite_true]
  field_simp

theorem shareOne (c g b φ : ℝ) (hg : 0 < g) (hp : 0 < φ) :
    density c g b φ true * φ = 1 ↔ b * c = g := by
  rw [ordinaryShare c g b φ hg hp, div_eq_iff hg.ne', one_mul]

theorem splitThird : density 1 6 2 2 true * 2 = 1/3 := by
  norm_num [density]

theorem tripleTwoThirds : density 2 6 2 2 true * 2 = 2/3 := by
  norm_num [density]

theorem maynardCut (c g b m ray : ℝ) (hg : 0 < g) (hc : 0 < c) (hb : 0 < b) :
    m < b * c / g * (ray / 4) ↔ 4 * m * g / (b * c) < ray := by
  field_simp

def hit {α : Type} (s : Finset α) (cond : α → Prop) [DecidablePred cond] : ℕ :=
  (s.filter cond).card

theorem hitPositive {α : Type} (s : Finset α) (cond : α → Prop) [DecidablePred cond] :
    0 < hit s cond ↔ ∃ x ∈ s, cond x := by
  simp [hit, Finset.card_pos, Finset.Nonempty]

def pairs (A B : Finset ℕ) (f N : ℕ) : ℕ :=
  hit A (fun u => 0 < hit B (fun v => (u + v) % f = N % f))

def triples (A B C : Finset ℕ) (f N : ℕ) : ℕ :=
  hit A (fun u => 0 < hit B (fun v => 0 < hit C (fun w => (u + v + w) % f = N % f)))

theorem pairSupport (A B : Finset ℕ) (f N : ℕ) :
    0 < pairs A B f N ↔ ∃ u ∈ A, ∃ v ∈ B, (u + v) % f = N % f := by
  simp only [pairs, hitPositive]

theorem tripleSupport (A B C : Finset ℕ) (f N : ℕ) :
    0 < triples A B C f N ↔
      ∃ u ∈ A, ∃ v ∈ B, ∃ w ∈ C, (u + v + w) % f = N % f := by
  simp only [triples, hitPositive]

theorem residueWall (p q : ℕ) (hp : p % 3 = 1) (hq : q % 3 = 1) :
    (p + q) % 3 = 2 ∧ (p + 2) % 3 = 0 := by omega

theorem zeroPairs (N : ℕ) (h : N % 3 ≠ 2) : pairs {1} {1} 3 N = 0 := by
  apply Nat.eq_zero_of_not_pos
  rw [pairSupport]
  simp [show (1+1 : ℕ) % 3 = 2 by decide, Ne.symm h]

theorem zeroTriples (N : ℕ) (h : N % 3 ≠ 0) : triples {1} {1} {1} 3 N = 0 := by
  apply Nat.eq_zero_of_not_pos
  rw [tripleSupport]
  simp only [Finset.mem_singleton, exists_eq_left, show (1+1+1 : ℕ) % 3 = 0 by decide]
  exact Ne.symm h

theorem differentSigns : pairs {1} {2} 3 0 > 0 := by decide +kernel

end NonAbelianChebotarevPrimes.CyclotomicCounts
