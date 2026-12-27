import GeneralizedFermatOrderThree.OrderBudget
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralizedFermatOrderThree

noncomputable section

def L (a : ℕ) := Real.log a
def peak (a b c : ℕ) := max a (max b c)
def mass (k a b c : ℕ) := (L (thin k a) + L (thin 4 b) + L (thin 4 c))/3

structure Primitive (a b c : ℕ) : Prop where
  posA : 0 < a
  posB : 0 < b
  posC : 0 < c
  triangle : a+b=c ∨ a+c=b ∨ b+c=a
  first : Nat.Coprime a b
  second : Nat.Coprime a c
  third : Nat.Coprime b c

/-- The spectral and local inputs after summing over places.
The X row measures its first slot. The D row is the mean of both orders.
All rows refer only to the terms of the sum, before any power substitutions. -/
structure Comparisons : Prop where
  x : ∀ a b c : ℕ, Primitive a b c → ∀ k : ℕ, k = 3 ∨ k = 4 →
    (if k = 3 then (10009:ℝ)/100000 else 10729/100000)*L a <
      L (peak a b c)/12 + 855/1000*L 2 + 3/8*mass k a b c
  d : ∀ a b c : ℕ, Primitive a b c → 5*a ≤ peak a b c →
    17311/200000*(L b+L c) <
      L (peak a b c)/6 + 386/1000*L 2 + 677973/2600000*mass 3 a b c

theorem logNatMono {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : L a ≤ L b :=
  Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

theorem logNatNonneg {a : ℕ} (ha : 0 < a) : 0 ≤ L a :=
  Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr ha)

theorem logNatMul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    L (a*b) = L a + L b := by
  unfold L
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')]

theorem logNatPow (a n : ℕ) : L (a^n) = n * L a := by
  unfold L
  rw [Nat.cast_pow, Real.log_pow]

theorem logFive : L 5 ≤ 2322/1000 * L 2 := by
  have h := logNatMono (a:=5^1000) (b:=2^2322) (by decide +kernel) (by decide +kernel)
  rw [logNatPow, logNatPow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith

theorem massNonneg (k a b c : ℕ) : 0 ≤ mass k a b c := by
  unfold mass
  have h₁ := logNatNonneg (thinPos k a)
  have h₂ := logNatNonneg (thinPos 4 b)
  have h₃ := logNatNonneg (thinPos 4 c)
  linarith

theorem logSmallSlot {a b c : ℕ} (h : Primitive a b c)
    (hs : 5*a ≤ peak a b c) :
    2*L (peak a b c) - 322/1000*L 2 ≤ L b + L c := by
  have bound : 4*peak a b c ≤ 5*b ∧ c = peak a b c ∨
      4*peak a b c ≤ 5*c ∧ b = peak a b c := by
    have ha := h.posA
    rcases h.triangle with h | h | h <;> unfold peak at * <;> omega
  have h4 : L 4 = 2*L 2 := by
    have eq := logNatPow 2 2
    norm_num at eq
    exact eq
  have pos : 0 < peak a b c := h.posA.trans_le (le_max_left _ _)
  rcases bound with ⟨le,eq⟩ | ⟨le,eq⟩
  · have aux := logNatMono (Nat.mul_pos (by decide) pos) le
    rw [logNatMul (by decide) pos, logNatMul (by decide) h.posB] at aux
    linarith [logFive, congrArg L eq]
  · have aux := logNatMono (Nat.mul_pos (by decide) pos) le
    rw [logNatMul (by decide) pos, logNatMul (by decide) h.posC] at aux
    linarith [logFive, congrArg L eq]

theorem mixedSlope (I : Comparisons) {a b c : ℕ} (h : Primitive a b c) :
    L (peak a b c) < 65*L 2 + 2033919/50258*mass 3 a b c := by
  have hp := logNatNonneg (a:=2) (by decide)
  by_cases hs : 5*a ≤ peak a b c
  · linarith only [hp, I.d a b c h hs, logSmallSlot h hs]
  · have pos : 0 < peak a b c := h.posA.trans_le (le_max_left _ _)
    have hle := logNatMono pos (le_of_not_ge hs)
    rw [logNatMul (by decide) h.posA] at hle
    have x := I.x a b c h 3 (.inl rfl)
    simp only [ite_true] at x
    linarith only [hp, x, logFive, hle, massNonneg 3 a b c]

theorem highSlope (I : Comparisons) {a b c : ℕ} (h : Primitive a b c)
    (he : peak a b c = a) :
    L (peak a b c) < 36*L 2 + 112500/7187*mass 4 a b c := by
  have x := I.x a b c h 4 (.inr rfl)
  norm_num only [show (4:ℕ) ≠ 3 by decide, ite_false, he] at x ⊢
  linarith only [x, logNatNonneg (a:=2) (by decide)]

end

#print axioms logNatMono
#print axioms logNatNonneg
#print axioms logNatMul
#print axioms logNatPow
#print axioms logFive
#print axioms massNonneg
#print axioms logSmallSlot
#print axioms mixedSlope
#print axioms highSlope

end GeneralizedFermatOrderThree
