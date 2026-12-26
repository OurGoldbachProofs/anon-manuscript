import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting

/-- Dimensions of the isogeny exact sequence. e and e' are rational
kernel dimensions, t the dimension of rational full torsion, and 2h
the rank of the alternating pairing on the dual Selmer group. -/
def CasselsTate (a b e e' t full : ℕ) : Prop :=
  ∃ h : ℕ, 2*h ≤ b ∧ full + e + e' + 2*h = a + b + t

def Kummer (t full rank sha phiSha : ℕ) : Prop :=
  full = t + rank + sha ∧ phiSha ≤ sha

/-- A consequence of finiteness of the primary part and alternating duality. -/
def FiniteShaParity (sha : ℕ) : Prop := ∃ h, sha = 2*h

/-- The sign convention for the parity theorem, including rational torsion. -/
def SignLaw (e e' a b : ℕ) (w : ℤ) : Prop :=
  w = (-1 : ℤ)^(a+b+e+e')

theorem full_small {a b e e' t full : ℕ}
    (ct : CasselsTate a b e e' t full) (hb : b ≤ 1) :
    full + e + e' = a + b + t := by
  obtain ⟨h, _, _⟩ := ct
  omega

theorem zero_rank {a b e e' t full rank sha phiSha : ℕ}
    (ct : CasselsTate a b e e' t full) (kum : Kummer t full rank sha phiSha)
    (eq : a+b = e+e') :
    full = t ∧ rank = 0 ∧ sha = 0 ∧ phiSha = 0 := by
  obtain ⟨h, _, _⟩ := ct
  obtain ⟨_, _⟩ := kum
  omega

theorem minimal_rank {a b e e' t full rank sha phiSha r : ℕ} {w : ℤ}
    (ct : CasselsTate a b e e' t full) (kum : Kummer t full rank sha phiSha)
    (par : r = 1 → FiniteShaParity sha) (sign : SignLaw e e' a b w)
    (hr : r ≤ 1) (eq : a+b = r + (e+e')) :
    full = t + r ∧ rank = r ∧ sha = 0 ∧ phiSha = 0 ∧ w = (-1 : ℤ)^r := by
  have hw : w = (-1 : ℤ)^r := by
    rw [sign, eq, add_assoc (r + _), add_assoc r, ← two_mul, pow_add, pow_mul]
    norm_num
  obtain ⟨h, _, _⟩ := ct
  obtain ⟨_, _⟩ := kum
  by_cases he : r = 1
  · obtain ⟨j,hj⟩ := par he
    omega
  · omega

/-- Even parity and the two isogeny sizes alone need not specify the full size. -/
theorem ambiguous_radical :
    CasselsTate 0 2 0 0 0 0 ∧ CasselsTate 0 2 0 0 0 2 ∧ SignLaw 0 0 0 2 1 :=
  ⟨⟨1,by decide,by decide⟩, ⟨0,by decide,by decide⟩, by unfold SignLaw; decide⟩

theorem torsion_floor {t full rank sha phiSha : ℕ}
    (h : Kummer t full rank sha phiSha) (ht : 1 ≤ t) : 1 ≤ full := by
  obtain ⟨_,_⟩ := h
  omega

/-- For moving quadratic coefficients the virtual unit and ideal class
contributions have to be measured in the field for that particular twist. -/
theorem moving_rank_test {units classes localRank a b : ℕ} {ratio : ℤ}
    (rankNullity : b + localRank = units + classes)
    (cassels : (a : ℤ) - b = ratio) :
    (a = 0 ∧ b = 0) ↔ ratio = 0 ∧ localRank = units + classes := by
  omega

end OddPrimeSelmerLifting
