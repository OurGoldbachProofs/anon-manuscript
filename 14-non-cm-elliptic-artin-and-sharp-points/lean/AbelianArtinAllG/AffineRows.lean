import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AbelianArtinAllG.AffineRows

/-- A form is kept with its scale. The offset moves additively. -/
def act {V T : Type} [Add T] (σ : V → V) (b : V) (f : V → T) (a : T) :=
  (f ∘ σ, a + f b)

theorem stationary {V T : Type} [AddGroup T] (σ : V → V) (b : V)
    (f : V → T) (a : T) :
    act σ b f a = (f,a) ↔ f ∘ σ = f ∧ f b = 0 := by
  simp [act]

theorem affine_law {V T : Type} [Add V] [AddGroup T] (σ τ : V → V)
    (b d : V) (f : V → T) (a : T) (h : ∀ x y, f (x+y) = f x+f y) :
    act τ d (act σ b f a).1 (act σ b f a).2 =
      act (σ ∘ τ) (b+σ d) f a := by
  simp [act, Function.comp_assoc, h, add_assoc]

theorem conjugate_origin {V T : Type} [AddCommGroup V] [AddCommGroup T]
    (σ : V → V) (b t : V) (f : V →+ T) (h : ∀ v, f (σ v) = f v) :
    f (b+σ t-t) = f b := by simp [h]

theorem stable_hyperplane {V T : Type} [Zero T] (f : V → T)
    (σ : V → V) (h : f ∘ σ = f) (x : V) : f (σ x) = 0 ↔ f x = 0 := by
  rw [← Function.comp_apply (f := f) (g := σ), h]

def lines (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => q^n + lines q n

theorem line_degree (q n : ℕ) : lines q n*q + 1 = q^n + lines q n := by
  induction n with
  | zero => simp [lines]
  | succ n ih =>
    rw [lines, add_mul, pow_succ, add_assoc, ih]

theorem label_ratio (q n r : ℕ) :
    (q-1)*q^r*lines q n = (q^n-1)*q^r := by
  by_cases h : q = 0
  · subst q
    cases n <;> simp
  have hh : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr h
  have he : (q-1)*lines q n = q^n-1 := by
    rw [Nat.sub_mul, one_mul, Nat.mul_comm q]
    have hl := line_degree q n
    omega
  rw [mul_right_comm, he]

theorem line_multiplicity (q n : ℕ) (h : 0 < n) : 1 ≤ lines q n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [lines]
    | succ n => exact le_trans (ih (Nat.succ_pos _)) (Nat.le_add_left _ _)

theorem tail_charges {q k h m : ℕ} (hq : 1 ≤ q)
    (hk : k+h ≤ m) : q^k*q^h ≤ q^m := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right hq hk

end AbelianArtinAllG.AffineRows

#print axioms AbelianArtinAllG.AffineRows.stationary
#print axioms AbelianArtinAllG.AffineRows.affine_law
#print axioms AbelianArtinAllG.AffineRows.conjugate_origin
#print axioms AbelianArtinAllG.AffineRows.stable_hyperplane
#print axioms AbelianArtinAllG.AffineRows.line_degree
#print axioms AbelianArtinAllG.AffineRows.label_ratio
#print axioms AbelianArtinAllG.AffineRows.line_multiplicity
#print axioms AbelianArtinAllG.AffineRows.tail_charges
