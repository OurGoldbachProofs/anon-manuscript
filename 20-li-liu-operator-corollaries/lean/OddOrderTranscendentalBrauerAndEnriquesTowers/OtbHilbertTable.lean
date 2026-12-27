import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Hilbert signs on rational square-class generators.
As a place, zero means infinity. As a generator, zero means minus one. -/

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Hilbert

def Generator (p : ℕ) : Prop := p = 0 ∨ Nat.Prime p

def pulse (v p : ℕ) (s : ℤ) : ℤ := if v = p then s else 1

def residue (p : ℕ) (n : ℤ) : ℤ :=
  if h : Nat.Prime p then @legendreSym p ⟨h⟩ n else 1

/-- The row for minus one is also the diagonal. -/
def negRow (p v : ℕ) : ℤ :=
  if p = 0 then pulse v 0 (-1) * pulse v 2 (-1)
  else if p = 2 then 1
  else pulse v p (residue p (-1)) * pulse v 2 ((-1)^(p/2))

def twoRow (p v : ℕ) : ℤ :=
  pulse v p (residue p 2) * pulse v 2 (ZMod.χ₈ p)

def oddPair (p q v : ℕ) : ℤ :=
  pulse v q (residue q p) * pulse v p (residue p q) *
    pulse v 2 ((-1)^(p/2 * (q/2)))

def entry (p q v : ℕ) : ℤ :=
  if p = 0 then negRow q v
  else if q = 0 ∨ p = q then negRow p v
  else if p = 2 then twoRow q v
  else if q = 2 then twoRow p v
  else oddPair p q v

variable {S : Finset ℕ} {p q : ℕ}

theorem prod_pulse (h : p ∈ S) (s : ℤ) : ∏ v ∈ S, pulse v p s = s := by
  unfold pulse
  rw [Finset.prod_ite_eq', ite_eq_left h]

theorem neg_one_power_cancel (n : ℕ) : (-1 : ℤ)^n * (-1)^n = 1 := by
  rw [← sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

theorem residue_at_prime (hp : Nat.Prime p) (n : ℤ) :
    residue p n = @legendreSym p ⟨hp⟩ n := by
  rw [residue, dite_eq_left hp]

theorem prod_negRow (h₀ : 0 ∈ S) (h₂ : 2 ∈ S) (hp : Generator p) (h : p ∈ S) :
    ∏ v ∈ S, negRow p v = 1 := by
  rcases hp with rfl|hp
  · simp only [negRow, ↓reduceIte, Finset.prod_mul_distrib, prod_pulse h₀, prod_pulse h₂]
    decide
  by_cases hp₂ : p = 2
  · simp [negRow,hp₂]
  have : Fact p.Prime := ⟨hp⟩
  simp only [negRow, hp.ne_zero, hp₂, ↓reduceIte, Finset.prod_mul_distrib,
    prod_pulse h, prod_pulse h₂, residue_at_prime hp, legendreSym.at_neg_one hp₂,
    ZMod.χ₄_eq_neg_one_pow (hp.mod_two_eq_one_iff_ne_two.mpr hp₂)]
  exact neg_one_power_cancel _

theorem prod_twoRow (h₂ : 2 ∈ S) (hp : Nat.Prime p) (hp₂ : p ≠ 2) (h : p ∈ S) :
    ∏ v ∈ S, twoRow p v = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : ((2 : ℤ) : ZMod p) ≠ 0 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using ZMod.prime_ne_zero p 2 hp₂
  unfold twoRow
  rw [Finset.prod_mul_distrib, prod_pulse h, prod_pulse h₂, residue_at_prime hp,
    ← legendreSym.at_two hp₂]
  rcases legendreSym.eq_one_or_neg_one p hn with e|e <;> rw [e] <;> decide

theorem prod_oddPair (h₂ : 2 ∈ S) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp₂ : p ≠ 2) (hq₂ : q ≠ 2) (hne : p ≠ q) (h : p ∈ S) (h' : q ∈ S) :
    ∏ v ∈ S, oddPair p q v = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  unfold oddPair
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_pulse h, prod_pulse h',
    prod_pulse h₂, residue_at_prime hp, residue_at_prime hq,
    legendreSym.quadratic_reciprocity hp₂ hq₂ hne]
  exact neg_one_power_cancel _

theorem prod_entry (h₀ : 0 ∈ S) (h₂ : 2 ∈ S) (hp : Generator p) (hq : Generator q)
    (h : p ∈ S) (h' : q ∈ S) : ∏ v ∈ S, entry p q v = 1 := by
  by_cases hp₀ : p = 0
  · simp only [entry, hp₀, ↓reduceIte]
    exact prod_negRow h₀ h₂ hq h'
  by_cases he : q = 0 ∨ p = q
  · simp only [entry,hp₀,he,↓reduceIte]
    exact prod_negRow h₀ h₂ hp h
  obtain ⟨hq₀,hne⟩ := not_or.mp he
  have hp' := hp.resolve_left hp₀
  have hq' := hq.resolve_left hq₀
  by_cases hp₂ : p = 2
  · simp only [entry,hp₀,he,ite_eq_left hp₂,↓reduceIte]
    exact prod_twoRow h₂ hq' (hp₂ ▸ Ne.symm hne) h'
  by_cases hq₂ : q = 2
  · simp only [entry,hp₀,he,hp₂,ite_eq_left hq₂,↓reduceIte]
    exact prod_twoRow h₂ hp' hp₂ h
  simp only [entry,hp₀,he,hp₂,hq₂,↓reduceIte]
  exact prod_oddPair h₂ hp' hq' hp₂ hq₂ hne h h'

theorem entry_sign (hp : Generator p) (hq : Generator q) (v : ℕ) :
    entry p q v = 1 ∨ entry p q v = -1 := by
  apply Int.isUnit_iff.mp
  apply isUnit_of_dvd_one
  let S : Finset ℕ := {0,2,p,q,v}
  rw [← prod_entry (S := S) (by simp [S]) (by simp [S]) hp hq (by simp [S]) (by simp [S])]
  exact Finset.dvd_prod_of_mem _ (by simp [S])

theorem entry_comm (p q v : ℕ) : entry p q v = entry q p v := by
  by_cases h : p = q
  · rw [h]
  by_cases hp : p = 0
  · simp [entry,hp,show q ≠ 0 from hp ▸ Ne.symm h]
  by_cases hq : q = 0
  · simp [entry,hq,hp]
  simp only [entry,hp,hq,h,Ne.symm h,or_self,↓reduceIte]
  split_ifs with h₁ h₂
  · exact (h (h₁.trans h₂.symm)).elim
  · rfl
  · rfl
  unfold oddPair
  rw [mul_comm (q/2), mul_comm (pulse v q _)]

end Hilbert
end OddOrderTranscendentalBrauerAndEnriquesTowers
