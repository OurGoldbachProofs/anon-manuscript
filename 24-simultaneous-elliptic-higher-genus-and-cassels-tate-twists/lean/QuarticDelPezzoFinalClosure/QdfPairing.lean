module
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Data.Nat.Find

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdf

variable {A C : Type} [AddCommGroup A] [AddCommGroup C]

def twoRad (B : A →+ A →+ C) (a : A) : Prop :=
  (2 : ℕ) • a = 0 ∧ ∀ x : A, (2 : ℕ) • x = 0 → B a x = 0

theorem balance (B : A →+ A →+ C) (m : ℕ) (x y : A) :
    B (m • x) y = B x (m • y) := by
  rw [map_nsmul, AddMonoidHom.nsmul_apply, map_nsmul]

theorem doubled_rad (B : A →+ A →+ C) (n : ℕ)
    (h : ∀ x : A, (2^(n+2) : ℕ) • x = 0) (x : A) :
    twoRad B ((2^(n+1) : ℕ) • x) := by
  constructor
  · rw [← mul_nsmul, ← Nat.pow_succ]
    exact h x
  intro y hy
  rw [Nat.pow_succ, mul_nsmul, balance B 2, hy, map_zero]

/-- A nonzero radical of the restriction to two-torsion contains
two distinct nonzero elements. No perfection assumption on that restriction. -/
theorem no_singleton (B : A →+ A →+ C)
    (bounded : ∃ n : ℕ, ∀ x : A, (2^n : ℕ) • x = 0)
    (alt : ∀ x, B x x = 0) (nd : ∀ x, (∀ y, B x y = 0) → x = 0)
    (a : A) (ha : twoRad B a) (tiny : ∀ x, twoRad B x → x = 0 ∨ x = a) :
    a = 0 := by
  classical
  have h := Nat.find_spec bounded
  have min : ∀ j, j < Nat.find bounded → ¬∀ x : A, (2^j : ℕ) • x = 0 :=
    fun _ lt e => (Nat.not_le.mpr lt) (Nat.find_min' bounded e)
  generalize Nat.find bounded = n at h min
  match n with
  | 0 => simpa using h a
  | 1 => exact nd a fun y => ha.2 y (by simpa using h y)
  | n+2 =>
    have ex := min (n+1) (by omega)
    push Not at ex
    obtain ⟨x,hx⟩ := ex
    obtain ⟨y,hy⟩ : ∃ y, B ((2^(n+1) : ℕ) • x) y ≠ 0 := by
      by_contra! no
      exact hx (nd _ no)
    rw [balance] at hy
    have hx' := (tiny _ (doubled_rad B n h x)).resolve_left hx
    rcases tiny _ (doubled_rad B n h y) with e|e
    · exact False.elim (hy (by rw [e,map_zero]))
    · exact False.elim (hy (by rw [e,← hx',map_nsmul,alt,nsmul_zero]))

theorem image_tiny {S : Type} (p : S → A) (B : A →+ A →+ C)
    (image : ∀ x : A, (2 : ℕ) • x = 0 ↔ ∃ s, p s = x)
    (a : S) (cut : ∀ s, (∀ t, B (p s) (p t) = 0) → p s = 0 ∨ p s = p a)
    (x : A) (h : twoRad B x) : x = 0 ∨ x = p a := by
  obtain ⟨s,rfl⟩ := (image x).mp h.1
  exact cut s (fun t => h.2 _ ((image _).mpr ⟨t,rfl⟩))

end Qdf
