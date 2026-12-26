import OddPrimeSelmerLifting.Wild
import OddPrimeSelmerLifting.Descent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting

namespace Witnesses
variable {R : Type} [CommRing R] {p : ℕ} (ι : ZMod p →+* R)
  (δ : R) (D : ZMod p)

/-- A step of binary powering in a quadratic residue algebra. -/
theorem step (hs : δ^2 = ι D) {x : R} {a b c d : ZMod p} {m n : ℕ}
    (hm : x^m = ι a + ι b * δ) (hn : x^n = ι c + ι d * δ)
    (e f : ZMod p) (h₁ : a*c + D*b*d = e) (h₂ : a*d + b*c = f) :
    x^(m+n) = ι e + ι f * δ := by
  rw [pow_add, hm, hn, ← h₁, ← h₂]
  simp only [map_mul, map_add]
  linear_combination ι b * ι d * hs

theorem initial {x : R} {a b : ZMod p} (h : x = ι a + ι b * δ) :
    x^1 = ι a + ι b * δ := by rwa [pow_one]

section
variable (f : ZMod 11 →+* R)
theorem first_residue (hs : δ^2 = f 2) :
    (1+δ)^40 = f 5 + f 10 * δ := by
  have a := initial f δ (x := 1+δ) (a := 1) (b := 1) (by simp)
  have b := step f δ 2 hs a a 3 2 (by decide) (by decide)
  have c := step f δ 2 hs b b 6 1 (by decide) (by decide)
  have d := step f δ 2 hs c c 5 1 (by decide) (by decide)
  have e := step f δ 2 hs d d 5 10 (by decide) (by decide)
  have g := step f δ 2 hs e e 5 1 (by decide) (by decide)
  exact step f δ 2 hs g d 5 10 (by decide) (by decide)
end

theorem third_residue (f : ZMod 17 →+* R) (hs : δ^2 = f 210) :
    (f 29 + f 2 * δ)^96 = f 8 + f 6 * δ := by
  have a := initial f δ (a := 29) (b := 2) rfl
  have b := step f δ 210 hs a a 15 14 (by decide) (by decide)
  have c := step f δ 210 hs b b 7 12 (by decide) (by decide)
  have d := step f δ 210 hs c c 12 15 (by decide) (by decide)
  have e := step f δ 210 hs d d 15 3 (by decide) (by decide)
  have g := step f δ 210 hs e e 7 5 (by decide) (by decide)
  have h := step f δ 210 hs g g 12 2 (by decide) (by decide)
  exact step f δ 210 hs h g 8 6 (by decide) (by decide)

theorem cube_residue (f : ZMod 29 →+* R) (hs : δ^2 = f 2) :
    (1+δ)^280 = 1 := by
  have a := initial f δ (x := 1+δ) (a := 1) (b := 1) (by simp)
  have b := step f δ 2 hs a a 3 2 (by decide) (by decide)
  have c := step f δ 2 hs b b 17 12 (by decide) (by decide)
  have d := step f δ 2 hs c c 26 2 (by decide) (by decide)
  have e := step f δ 2 hs d b 28 0 (by decide) (by decide)
  have g : (1+δ)^20 = f 1 + f 0 * δ := step f δ 2 hs e e 1 0 (by decide) (by decide)
  rw [show 280 = 20*14 from rfl, pow_mul, g]
  simp

theorem noncube_residue (f : ZMod 101 →+* R) (hs : δ^2 = f 2) :
    (1+δ)^3400 = f 50 + f 54 * δ := by
  have a := initial f δ (x := 1+δ) (a := 1) (b := 1) (by simp)
  have b := step f δ 2 hs a a 3 2 (by decide) (by decide)
  have c := step f δ 2 hs b b 17 12 (by decide) (by decide)
  have d := step f δ 2 hs c c 72 4 (by decide) (by decide)
  have e := step f δ 2 hs d d 65 71 (by decide) (by decide)
  have g := step f δ 2 hs e e 66 39 (by decide) (by decide)
  have h : (1+δ)^34 = f 51 + f 47 * δ := step f δ 2 hs g b 51 47 (by decide) (by decide)
  have j := step f δ 2 hs h h 50 47 (by decide) (by decide)
  have l : (1+δ)^102 = f 100 + f 0 * δ := step f δ 2 hs h j 100 0 (by decide) (by decide)
  have s : (1+δ)^204 = f 1 + f 0 * δ := step f δ 2 hs l l 1 0 (by decide) (by decide)
  have t : (1+δ)^136 = f 50 + f 54 * δ := step f δ 2 hs l h 50 54 (by decide) (by decide)
  rw [show 3400 = 204*16+136 from rfl, pow_add, pow_mul, s, t]
  simp

theorem same_progression :
    Nat.Prime 29 ∧ Nat.Prime 101 ∧ 29 % 72 = 101 % 72 ∧
    (29^2-1)/3 = 280 ∧ (101^2-1)/3 = 3400 := by decide

/-- In F4 the residue of (x+y sqrt(d))/2, d = 5 mod 8,
has coordinates ((x-y)/2, y) in the integral basis. -/
theorem unit_collision :
    ((5-1)/2%2, 1%2) = (0,1) ∧ ((20-2)/2%2,2%2) = (1,0) ∧
    5^2+4 = 29 ∧ 20^2+4 = 101*2^2 := by decide

theorem second_residue : ((3-1)/2%2,1%2) = (1,1) ∧ 3^2 = 5 + 4 := by decide

/-- For D = 2310 the two columns are the unit and a prime quotient.
The two equations are imposed by the wild line and the tame line. -/
theorem fourth_kernel (a b : F)
    (wild : ray 1 (2*a+2*b,2*b))
    (tame : ray 2 (2*b,a)) : a = 0 ∧ b = 0 := by
  simp only [ray,one_mul] at wild tame
  have ha : 2*a = 0 := add_right_cancel (wild.symm.trans (zero_add _).symm)
  have h₂ : (2 : F) ≠ 0 := by decide
  have h := (mul_eq_zero.mp ha).resolve_left h₂
  rw [h] at tame
  exact ⟨h,(mul_eq_zero.mp ((mul_eq_zero.mp tame.symm).resolve_left h₂)).resolve_left h₂⟩

theorem fifth_kernel (a : F) (wild : ray 0 (0,2*a)) : a = 0 := by
  simp only [ray,zero_mul] at wild
  exact (mul_eq_zero.mp wild).resolve_left (by decide)

theorem nonminimal_even {full : ℕ} (h : CasselsTate 1 1 0 0 0 full) : full = 2 := by
  have := full_small h (by decide)
  omega

end Witnesses

end OddPrimeSelmerLifting
