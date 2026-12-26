import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Prime-power extraction for both binary norm forms, without a factoriality assumption. -/
namespace BinaryNorm
open QuadraticAlgebra

abbrev Order (b : ℤ) := QuadraticAlgebra ℤ (-1) b

variable {b p : ℤ} {u w : Order b}

theorem cancelConstant (hp : p ≠ 0) {x y : Order b}
    (e : algebraMap ℤ (Order b) p * x = algebraMap ℤ (Order b) p * y) : x = y := by
  have hr := congrArg re e
  have hi := congrArg im e
  simp only [re_mul, im_mul, algebraMap_re, algebraMap_im, mul_zero, zero_mul, add_zero] at hr hi
  exact QuadraticAlgebra.ext (mul_left_cancel₀ hp hr) (mul_left_cancel₀ hp hi)

theorem dividesOfReal (hp : Prime p) (hw : w.norm = p) (hi : ¬p ∣ w.im)
    (hr : p ∣ (w * u).re) : star w ∣ u := by
  have eq : w.im * (w * u).im = p * u.re - (w.re + b * w.im) * (w * u).re := by
    rw [← hw, norm_def, re_mul, im_mul]
    ring
  have hd : p ∣ w.im * (w * u).im := by
    rw [eq]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hr _)
  obtain ⟨v, hv⟩ := algebraMap_dvd_iff.mpr ⟨hr, (hp.dvd_or_dvd hd).resolve_left hi⟩
  refine ⟨v, cancelConstant hp.ne_zero ?_⟩
  calc
    _ = (w * star w) * u := by rw [← hw, algebraMap_norm_eq_mul_star]
    _ = star w * (w * u) := by ring
    _ = _ := by rw [hv]; ring

theorem eitherFactor (hp : Prime p) (hw : w.norm = p) (hi : ¬p ∣ w.im)
    (hu : p ∣ u.norm) : w ∣ u ∨ star w ∣ u := by
  have eq : (w * u).re * (star w * u).re = p * u.re ^ 2 - w.im ^ 2 * u.norm := by
    rw [← hw, re_mul, re_mul, re_star, im_star, norm_def, norm_def]
    ring
  have hd : p ∣ (w * u).re * (star w * u).re := by
    rw [eq]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hu _)
  rcases hp.dvd_or_dvd hd with h | h
  · exact Or.inr (dividesOfReal hp hw hi h)
  · left
    have hi' : ¬p ∣ (star w).im := by simpa only [im_star, dvd_neg] using hi
    simpa only [star_star] using dividesOfReal hp ((norm_star w).trans hw) hi' h

theorem powerSide (hp : Prime p) (hw : w.norm = p) (hi : ¬p ∣ w.im)
    (hu : ¬algebraMap ℤ (Order b) p ∣ u) (j : ℕ) (h : p ^ j ∣ u.norm) :
    w ^ j ∣ u ∨ star w ^ j ∣ u := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    have hp' : algebraMap ℤ (Order b) p = w * star w := by
      rw [← hw, algebraMap_norm_eq_mul_star]
    have aux {v q : Order b} (he : u = q * v) (hq : q.norm = p) :
        w ^ j ∣ v ∨ star w ^ j ∣ v := by
      apply ih
      · intro hd
        apply hu
        rw [he]
        exact dvd_mul_of_dvd_right hd q
      · rw [he, map_mul, hq, pow_succ'] at h
        exact (mul_dvd_mul_iff_left hp.ne_zero).mp h
    have noMix {v q r : Order b} (e : u = q * v) (er : q * r = w * star w)
        (hd : r ^ j ∣ v) (hj : j ≠ 0) : False := by
      apply hu
      rw [hp', ← er, e]
      exact mul_dvd_mul_left q ((dvd_pow_self _ hj).trans hd)
    have hd := (dvd_pow_self p (Nat.succ_ne_zero j)).trans h
    rcases eitherFactor hp hw hi hd with ⟨v, he⟩ | ⟨v, he⟩
    · left
      by_cases hj : j = 0
      · rw [hj, pow_one]; exact ⟨v, he⟩
      have ho := (aux he hw).resolve_right (fun hh => noMix he rfl hh hj)
      rw [pow_succ', he]
      exact mul_dvd_mul_left _ ho
    · right
      by_cases hj : j = 0
      · rw [hj, pow_one]; exact ⟨v, he⟩
      have ho := (aux he ((norm_star w).trans hw)).resolve_left
        (fun hh => noMix he (mul_comm _ _) hh hj)
      rw [pow_succ', he]
      exact mul_dvd_mul_left _ ho

theorem splitPower {j : ℕ} {t : ℤ} (hp : Prime p) (hw : w.norm = p) (hi : ¬p ∣ w.im)
    (hu : IsCoprime u.re u.im) (h : u.norm = t * p ^ j) :
    ∃ v : Order b, v.norm = t ∧ (u = w ^ j * v ∨ u = star w ^ j * v) := by
  have hx : ¬algebraMap ℤ (Order b) p ∣ u := by
    intro he
    exact hp.not_isUnit (hu.isUnit_of_dvd' (algebraMap_dvd_iff.mp he).1 (algebraMap_dvd_iff.mp he).2)
  have aux {q v : Order b} (e : u = q ^ j * v) (hn : q.norm = p) : v.norm = t := by
    rw [e, map_mul, map_pow, hn, mul_comm t] at h
    exact mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) h
  rcases powerSide hp hw hi hx j (by rw [h]; exact dvd_mul_left _ _) with ⟨v,e⟩ | ⟨v,e⟩
  · exact ⟨v, aux e hw, Or.inl e⟩
  · exact ⟨v, aux e ((norm_star w).trans hw), Or.inr e⟩

theorem eisenstein31 {z : Order (-1)} {j : ℕ} {t : ℤ}
    (hc : IsCoprime z.re z.im) (h : z.norm = t * 31 ^ j) :
    ∃ v : Order (-1), v.norm = t ∧ (z = (⟨6,1⟩ : Order (-1)) ^ j * v ∨
      z = (⟨5,-1⟩ : Order (-1)) ^ j * v) :=
  splitPower (w := (⟨6,1⟩ : Order (-1)))
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 31)) rfl (by decide) hc h

#print axioms cancelConstant
#print axioms dividesOfReal
#print axioms eitherFactor
#print axioms powerSide
#print axioms splitPower
#print axioms eisenstein31

theorem gaussian37 {z : Order 0} {j : ℕ} {t : ℤ}
    (hc : IsCoprime z.re z.im) (h : z.norm = t * 37 ^ j) :
    ∃ v : Order 0, v.norm = t ∧ (z = (⟨6,1⟩ : Order 0) ^ j * v ∨
      z = (⟨6,-1⟩ : Order 0) ^ j * v) :=
  splitPower (w := (⟨6,1⟩ : Order 0))
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 37)) rfl (by decide) hc h

#print axioms gaussian37

theorem gaussian41 {z : Order 0} {j : ℕ} {t : ℤ}
    (hc : IsCoprime z.re z.im) (h : z.norm = t * 41 ^ j) :
    ∃ v : Order 0, v.norm = t ∧ (z = (⟨5,4⟩ : Order 0) ^ j * v ∨
      z = (⟨5,-4⟩ : Order 0) ^ j * v) :=
  splitPower (w := (⟨5,4⟩ : Order 0))
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 41)) rfl (by decide) hc h

#print axioms gaussian41

theorem eisenstein37 {z : Order (-1)} {j : ℕ} {t : ℤ}
    (hc : IsCoprime z.re z.im) (h : z.norm = t * 37 ^ j) :
    ∃ v : Order (-1), v.norm = t ∧ (z = (⟨7,3⟩ : Order (-1)) ^ j * v ∨
      z = (⟨4,-3⟩ : Order (-1)) ^ j * v) :=
  splitPower (w := (⟨7,3⟩ : Order (-1)))
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 37)) rfl (by decide) hc h

#print axioms eisenstein37

theorem eisenstein43 {z : Order (-1)} {j : ℕ} {t : ℤ}
    (hc : IsCoprime z.re z.im) (h : z.norm = t * 43 ^ j) :
    ∃ v : Order (-1), v.norm = t ∧ (z = (⟨7,1⟩ : Order (-1)) ^ j * v ∨
      z = (⟨6,-1⟩ : Order (-1)) ^ j * v) :=
  splitPower (w := (⟨7,1⟩ : Order (-1)))
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 43)) rfl (by decide) hc h

#print axioms eisenstein43

theorem eisenstein7 {z : Order (-1)} {j : ℕ} {t : ℤ}
    (hc : IsCoprime z.re z.im) (h : z.norm = t * 7 ^ j) :
    ∃ v : Order (-1), v.norm = t ∧ (z = (⟨3,1⟩ : Order (-1)) ^ j * v ∨
      z = (⟨2,-1⟩ : Order (-1)) ^ j * v) :=
  splitPower (w := (⟨3,1⟩ : Order (-1)))
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)) rfl (by decide) hc h

#print axioms eisenstein7

theorem gaussian17 {z : Order 0} {j : ℕ} {t : ℤ}
    (hc : IsCoprime z.re z.im) (h : z.norm = t * 17 ^ j) :
    ∃ v : Order 0, v.norm = t ∧ (z = (⟨4,1⟩ : Order 0) ^ j * v ∨
      z = (⟨4,-1⟩ : Order 0) ^ j * v) :=
  splitPower (w := (⟨4,1⟩ : Order 0))
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 17)) rfl (by decide) hc h

#print axioms gaussian17
end BinaryNorm
