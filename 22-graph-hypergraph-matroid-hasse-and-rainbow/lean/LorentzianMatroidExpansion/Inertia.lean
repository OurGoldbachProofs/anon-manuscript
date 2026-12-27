module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

abbrev Vec (I : Type) := I → ℝ
abbrev Kernel (I : Type) := I → I → ℝ
def form (A : Kernel I) (x y : Vec I) := ∑ i, ∑ j, A i j * x i * y j
def Symm (A : Kernel I) := ∀ i j, A i j = A j i
def OnePos (A : Kernel I) :=
  ∀ x y, 0 < form A x x → form A x x * form A y y ≤ form A x y ^ 2

def PositivePlane (A : Kernel I) (x y : Vec I) :=
  ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → 0 < form A (a • x + b • y) (a • x + b • y)

variable {A : Kernel I}

theorem Symm.flip (h : Symm A) (x y : Vec I) : form A x y = form A y x := by
  unfold form
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [h i j]; ring

theorem form_left (A : Kernel I) (a b : ℝ) (x y z : Vec I) :
    form A (a • x + b • y) z = a * form A x z + b * form A y z := by
  simp only [form, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem Symm.expand (h : Symm A) (a b : ℝ) (x y : Vec I) :
    form A (a • x + b • y) (a • x + b • y) =
    a^2 * form A x x + 2*a*b*form A x y + b^2*form A y y := by
  rw [form_left, h.flip x, h.flip y, form_left, form_left, h.flip y x]
  ring

theorem one_iff_no_plane (h : Symm A) : OnePos A ↔ ∀ x y, ¬ PositivePlane A x y := by
  constructor
  · intro u x y p
    have hx := p 1 0 (Or.inl one_ne_zero)
    simp only [one_smul, zero_smul, add_zero] at hx
    have z := p (-(form A x y)) (form A x x) (Or.inr hx.ne')
    rw [h.expand] at z
    nlinarith only [z, mul_le_mul_of_nonneg_left (u x y hx) hx.le]
  · intro p x y hx
    by_contra! e
    apply p x y
    intro a b hn
    rw [h.expand]
    by_cases hb : b = 0
    · subst b
      simpa using mul_pos (sq_pos_of_ne_zero (hn.resolve_right (not_not.mpr rfl))) hx
    apply pos_of_mul_pos_left _ hx.le
    nlinarith only [mul_pos (sq_pos_of_ne_zero hb) (sub_pos.mpr e),
      sq_nonneg (a*form A x x + b*form A x y)]

theorem one_of_cut (h : Symm A) (l : Vec I →ₗ[ℝ] ℝ)
    (hcut : ∀ x, l x = 0 → form A x x ≤ 0) : OnePos A := by
  rw [one_iff_no_plane h]
  intro x y hp
  by_cases e : l x = 0
  · have hx := hp 1 0 (Or.inl one_ne_zero)
    simp only [one_smul, zero_smul, add_zero] at hx
    exact (hcut x e).not_gt hx
  exact (hcut _ (by simp [mul_comm] : l (-(l y) • x + l x • y) = 0)).not_gt
    (hp _ _ (Or.inr e))

def functional (r : Vec I) : Vec I →ₗ[ℝ] ℝ where
  toFun x := ∑ i, r i * x i
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' a x := by simp [mul_sum, mul_left_comm]

theorem one_domination (h : Symm A) (w : Vec I)
    (hd : ∀ x, form A x x ≤ (∑ i, w i * x i)^2) : OnePos A := by
  apply one_of_cut h (functional w)
  intro x hx
  change ∑ i, w i * x i = 0 at hx
  simpa [hx] using hd x

theorem form_mul (a : ℝ) (A : Kernel I) (x y : Vec I) :
    form (fun i j => a * A i j) x y = a * form A x y := by
  simp only [form, mul_sum, mul_assoc]

theorem OnePos.scale (h : OnePos A) {a : ℝ} (ha : 0 ≤ a) : OnePos (fun i j => a * A i j) := by
  intro x y hx
  simp only [form_mul] at hx ⊢
  nlinarith only [mul_le_mul_of_nonneg_left (h x y (pos_of_mul_pos_right hx ha)) (sq_nonneg a)]

theorem OnePos.transfer (h : OnePos A) {B : Kernel J} (T : Vec J → Vec I)
    (e : ∀ x y, form B x y = form A (T x) (T y)) : OnePos B := by
  intro x y hx
  rw [e] at hx
  rw [e, e, e]
  exact h _ _ hx

theorem OnePos.diag (h : OnePos A) (v : Vec I) : OnePos (fun i j => A i j * v i * v j) := by
  apply h.transfer (fun x i => v i * x i)
  intro x y
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem one_zero : OnePos (fun _ _ : I => (0 : ℝ)) := by
  intro x y
  simp [form]

def point [DecidableEq I] (i : I) : Vec I := fun j => if j = i then 1 else 0

@[simp] theorem form_point [DecidableEq I] (i j : I) :
    form A (point i) (point j) = A i j := by
  simp [form, point, mul_ite]

theorem OnePos.af (h : OnePos A) (x y : Vec I) (hy : 0 ≤ form A y y) :
    form A x x * form A y y ≤ form A x y ^ 2 := by
  rcases lt_or_ge 0 (form A x x) with hx | hx
  · exact h x y hx
  exact (mul_nonpos_of_nonpos_of_nonneg hx hy).trans (sq_nonneg _)

end LorentzianMatroidExpansion
