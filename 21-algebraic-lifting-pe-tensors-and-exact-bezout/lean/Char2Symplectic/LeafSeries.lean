import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Network.Leaf
open PowerSeries
variable {K : Type} [Field K]

abbrev Series (K : Type) := PowerSeries (PowerSeries K)

def term (i j : ℕ) (s : Series K) : K := coeff j (coeff i s)

def shift (i j : ℕ) (s : Series K) : Series K := X^i * (C (X^j) * s)

theorem shiftTerm (a b i j : ℕ) (s : Series K) :
    term a b (shift i j s) =
    if i ≤ a then (if j ≤ b then term (a-i) (b-j) s else 0) else 0 := by
  unfold term shift
  rw [coeff_X_pow_mul']
  split
  · rw [coeff_C_mul,coeff_X_pow_mul']
  simp

theorem termAdd (i j : ℕ) (s t : Series K) :
    term i j (s+t) = term i j s + term i j t := by simp [term]

theorem termUnit : term 0 0 (1 : Series K) = 1 := by
  simp [term]

theorem constantTerm (s : Series K) :
    term 0 0 s = constantCoeff (constantCoeff s) := by
  rw [term, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]

def cleared (a b d : Series K) : Series K :=
  shift 2 2 1 + shift 0 3 a + shift 3 0 b + shift 1 1 d

theorem forcedTerms (a b d : Series K) (hz : cleared a b d = 0) :
    term 0 0 d = 0 ∧ 1 + term 1 1 d = 0 ∧
    term 0 0 a = 0 ∧ term 0 1 a = 0 ∧ term 1 0 b = 0 := by
  have h (i j : ℕ) := congrArg (term (K := K) i j) hz
  have h₁ := h 1 1
  have h₂ := h 2 2
  have h₃ := h 0 3
  have h₄ := h 0 4
  have h₅ := h 4 0
  have z (i j : ℕ) : term i j (0 : Series K) = 0 := by simp [term]
  norm_num [cleared,termAdd,shiftTerm,z,termUnit] at h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

/-- For two independent columns, the small determinant factors
through the constant map from the plane to the quotient. -/
theorem planeNonzero (a b d t : Series K) (c : K)
    (ht : term 0 0 t ≠ 0) (hd : d = C (C c) * t) :
    cleared a b d ≠ 0 := by
  intro hz
  obtain ⟨z,n,_⟩ := forcedTerms a b d hz
  rw [hd,constantTerm,map_mul,map_mul,constantCoeff_C,constantCoeff_C,
    ← constantTerm] at z
  have hc := (mul_eq_zero.mp z).resolve_right ht
  rw [hd,hc,map_zero,map_zero,zero_mul] at n
  simp [term] at n

/-- Subtract the second row from the first and the first column from
the second before taking the mixed coefficient. -/
theorem lineDet (p q r s : Series K) :
    (s + shift 1 0 p) * (s + shift 0 1 q) -
      (s + shift 1 0 p + shift 0 1 q + shift 1 1 r) * s =
      shift 1 1 (p*q - r*s) := by
  simp [shift]
  ring

theorem lineNonzero (p q r s : Series K) (x y u v t : K)
    (hn : x ≠ 0 ∨ y ≠ 0)
    (hu : u = term 0 1 (s + shift 1 0 p))
    (hv : v = term 1 0 (s + shift 0 1 q))
    (hl : x * term 0 0 p + y*u + t * term 0 0 s = 0)
    (hr : x*v + y * term 0 0 q + t * term 0 0 s = 0) :
    cleared (s + shift 1 0 p) (s + shift 0 1 q)
      ((s + shift 1 0 p) * (s + shift 0 1 q) -
       (s + shift 1 0 p + shift 0 1 q + shift 1 1 r) * s) ≠ 0 := by
  rw [lineDet]
  intro hz
  obtain ⟨_,n,h₀,h₁,h₂⟩ := forcedTerms _ _ _ hz
  rw [← hu] at h₁
  rw [← hv] at h₂
  norm_num [termAdd,shiftTerm] at h₀
  rw [h₀,h₁,mul_zero,mul_zero,add_zero,add_zero] at hl
  rw [h₀,h₂,mul_zero,mul_zero,zero_add,add_zero] at hr
  rw [shiftTerm] at n
  norm_num only [le_refl,↓reduceIte,Nat.sub_self] at n
  rw [constantTerm,map_sub,map_mul,map_mul,map_sub,map_mul,map_mul,
    ← constantTerm,← constantTerm,← constantTerm,← constantTerm,h₀,mul_zero,sub_zero] at n
  rcases hn with h|h
  · rw [(mul_eq_zero.mp hl).resolve_left h,zero_mul,add_zero] at n
    exact one_ne_zero n
  rw [(mul_eq_zero.mp hr).resolve_left h,mul_zero,add_zero] at n
  exact one_ne_zero n

end Char2Symplectic.Network.Leaf
