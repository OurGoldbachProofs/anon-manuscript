import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting

abbrev F := ZMod 3
abbrev Plane := F × F

/-- e = -1 in the tame plane and e = 1 in the mixed wild coordinates. -/
def tate (e : F) (x y : Plane) : F := x.1*y.2 + e*x.2*y.1

theorem tate_perfect (e : F) (he : e ≠ 0) (x : Plane) :
    (∀ y, tate e x y = 0) ↔ x = 0 := by
  constructor
  · intro h
    have h₁ := h (0,1)
    have h₂ := h (1,0)
    simp [tate,he] at h₁ h₂
    exact Prod.ext h₁ h₂
  · rintro rfl y
    simp [tate]

def ray (s : F) (x : Plane) : Prop := x.2 = s*x.1

theorem perpendicular (e s : F) (y : Plane) :
    (∀ x, ray s x → tate e x y = 0) ↔ ray (-e*s) y := by
  constructor
  · intro h
    have hx := h (1,s) (by simp [ray])
    simp only [tate, one_mul] at hx
    rw [ray, eq_neg_of_add_eq_zero_left hx]
    ring
  · intro h x hx
    rw [tate, show x.2 = _ from hx, show y.2 = _ from h]
    ring

theorem vertical_perp (e : F) (he : e ≠ 0) (y : Plane) :
    (∀ x : Plane, x.1 = 0 → tate e x y = 0) ↔ y.1 = 0 := by
  constructor
  · intro h
    simpa [tate,he] using h (0,1) rfl
  · intro h x hx
    simp [tate,h,hx]

/-- The cyclotomic self-pairing in the two character summands. -/
def cmPair (e : F) (x y : Plane × Plane) :=
  tate e x.1 y.2 - tate e y.1 x.2

theorem cm_alternating (e : F) (x : Plane × Plane) : cmPair e x x = 0 :=
  sub_self _

theorem cm_self_perp (e : F) (U V : Plane → Prop)
    (hU : ∀ a, (∀ b, V b → tate e a b = 0) ↔ U a)
    (hV : ∀ b, (∀ a, U a → tate e a b = 0) ↔ V b)
    (u : U 0) (v : V 0) (z : Plane × Plane) :
    (∀ w : Plane × Plane, U w.1 → V w.2 → cmPair e z w = 0) ↔ U z.1 ∧ V z.2 := by
  constructor
  · intro h
    exact ⟨(hU _).mp (fun b hb => by simpa [cmPair,tate] using h (0,b) u hb),
      (hV _).mp (fun a ha => by
        have e' := (sub_eq_zero.mp (h (a,0) ha v)).symm
        simpa [tate] using e')⟩
  · rintro ⟨ha,hb⟩ w h₁ h₂
    rw [cmPair, (hU _).mpr ha _ h₂, (hV _).mpr hb _ h₁, sub_zero]

/-- At a fresh prime, i and j record fixed vectors in the two kernels.
The Tamagawa factors of the two type IV fibres have orders 3^i and 3^j. -/
theorem fresh_images (i j l r : ℕ) (euler : l+r = i+j)
    (ratio : (3:ℕ)^l * 3^i = 3^i * 3^j) : l = j ∧ r = i := by
  rw [mul_comm] at ratio
  have h := Nat.eq_of_mul_eq_mul_left (by positivity) ratio
  have := (pow_right_strictMono₀ (by decide : (1:ℕ) < 3)).injective h
  omega

/-- Inert primes exchange which line is killed. -/
theorem inert_images (i j l r : ℕ) (inert : i+j=1) (euler : l+r=i+j)
    (ratio : (3:ℕ)^l * 3^i = 3^i * 3^j) :
    (i = 1 ∧ l = 0 ∧ r = 1) ∨ (i = 0 ∧ l = 1 ∧ r = 0) := by
  obtain ⟨_,_⟩ := fresh_images i j l r euler ratio
  omega

theorem split_images (i j l r : ℕ) (split : i=j) (euler : l+r=i+j)
    (ratio : (3:ℕ)^l * 3^i = 3^i * 3^j) : l = i ∧ r = i := by
  obtain ⟨_,_⟩ := fresh_images i j l r euler ratio
  omega

/-- A ramified quadratic twist of both unramified characters at q ≠ 3. -/
theorem moving_prime (l r : ℕ) (euler : l+r=0) : l = 0 ∧ r = 0 := by
  omega

end OddPrimeSelmerLifting
