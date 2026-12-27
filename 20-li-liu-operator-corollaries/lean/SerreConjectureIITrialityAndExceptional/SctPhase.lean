import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Five

open scoped Fin.CommRing
variable {K : Type} [Field K]
variable (z : K)

abbrev I := Fin 5
abbrev Mat (K : Type) := Matrix I I K

def phase (i : I) := z ^ i.val

theorem phaseZero : phase z 0 = 1 := by simp [phase]

theorem phaseOne : phase z 1 = z := by simp [phase]

theorem phaseAdd (h : z ^ 5 = 1) (i j : I) :
    phase z (i+j) = phase z i * phase z j := by
  unfold phase
  rw [← pow_add, Fin.val_add]
  have e := Nat.mod_add_div (i.val+j.val) 5
  conv => rhs; rw [← e,pow_add,pow_mul,h,one_pow,mul_one]

theorem phaseFaithful (h : IsPrimitiveRoot z 5) : Function.Injective (phase z) := by
  intro i j e
  have t : phase z (i-j) = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero j.val (h.ne_zero (by decide)))
    change phase z (i-j) * phase z j = 1 * phase z j
    rw [← phaseAdd z h.pow_eq_one, sub_add_cancel, one_mul,e]
  have d := (h.pow_eq_one_iff_dvd _).mp t
  have s : (i-j).val = 0 := by omega
  exact sub_eq_zero.mp (Fin.ext s)

def mono (a b c : I) : Mat K :=
  Matrix.of fun i j => if i = j + a then phase z (b*j+c) else 0

def X (K : Type) [Field K] : Mat K := Equiv.Perm.permMatrix K (finRotate 5).symm

def Z : Mat K := Matrix.diagonal (fun i : I => phase z i)

theorem shift : X K = mono (1 : K) 1 0 0 := by
  ext i j
  simp [X, mono, phase, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_sub_iff_add_eq,
    eq_comm]

theorem clock : Z z = mono z 0 1 0 := by
  ext i j
  simp [Z, mono, Matrix.diagonal_apply]
  split <;> simp_all

theorem unit : mono z 0 0 0 = 1 := by
  ext i j
  simp [mono,phaseZero,Matrix.one_apply]

theorem product (h : z ^ 5 = 1) (a b c d e f : I) :
    mono z a b c * mono z d e f = mono z (a+d) (b+e) (c+f+b*d) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (j+d)]
  · simp only [mono,Matrix.of_apply, ↓reduceIte]
    rw [show j+d+a = j+(a+d) by ring, show (b+e)*j+(c+f+b*d) = (b*(j+d)+c)+(e*j+f) by ring,
      phaseAdd z h (b*(j+d)+c) (e*j+f)]
    split <;> simp
  · intro k _ hk
    simp [mono,hk]
  · simp

end SerreConjectureIITrialityAndExceptional.Five
