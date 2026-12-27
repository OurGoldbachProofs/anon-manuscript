module
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace LorentzianMatroidExpansion.Walk

variable {α : Type*} [Fintype α]

/-- The edge mass includes both orientations. Isolated vertices are permitted. -/
structure Graph (α : Type*) where
  w : α → α → ℝ
  nn : ∀ x y, 0 ≤ w x y
  symm : ∀ x y, w x y = w y x

namespace Graph
variable (G : Graph α)

def deg (x : α) := ∑ y, G.w x y

def mass := ∑ x, G.deg x

def total (f : α → ℝ) := ∑ x, G.deg x * f x

def inner (f g : α → ℝ) := ∑ x, G.deg x * f x * g x

def cross (f g : α → ℝ) := ∑ x, ∑ y, G.w x y * f x * g y

def energy (f g : α → ℝ) := G.inner f g - G.cross f g

def step (f : α → ℝ) (x : α) := (∑ y, G.w x y * f y) / G.deg x

/-- Connectivity on the positive-degree support, by propagation along edges. -/
def Connected : Prop :=
  ∀ f : α → ℝ, (∀ x y, 0 < G.w x y → f x = f y) →
    ∀ x y, 0 < G.deg x → 0 < G.deg y → f x = f y

/-- One-sided Rayleigh bound, including all noncentered test functions. -/
def Spectral (c : ℝ) : Prop :=
  ∀ f, G.cross f f ≤ c * G.inner f f + (1-c) * (G.total f ^ 2 / G.mass)

theorem deg_nn (x : α) : 0 ≤ G.deg x := sum_nonneg fun y _ => G.nn x y

theorem row_zero {x : α} (h : G.deg x = 0) (y : α) : G.w x y = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun j _ => G.nn x j)).mp h y (mem_univ y)

theorem mass_nn : 0 ≤ G.mass := sum_nonneg fun x _ => G.deg_nn x

theorem step_mul (f : α → ℝ) (x : α) :
    G.deg x * G.step f x = ∑ y, G.w x y * f y := by
  unfold step
  by_cases h : G.deg x = 0
  · simp [h, G.row_zero h]
  exact mul_div_cancel₀ _ h

theorem step_total (f : α → ℝ) : G.total (G.step f) = G.total f := by
  simp only [total, G.step_mul]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by simp [deg, sum_mul, G.symm y]

theorem inner_step (f g : α → ℝ) : G.inner f (G.step g) = G.cross f g := by
  apply sum_congr rfl
  intro x _
  simp only [mul_right_comm (G.deg x) (f x), G.step_mul, sum_mul]
  exact sum_congr rfl fun y _ => mul_right_comm _ _ _

theorem cross_symm (f g : α → ℝ) : G.cross f g = G.cross g f := by
  unfold cross
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
    rw [G.symm x y, mul_right_comm]

theorem inner_symm (f g : α → ℝ) : G.inner f g = G.inner g f :=
  sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem energy_symm (f g : α → ℝ) : G.energy f g = G.energy g f := by
  rw [energy, energy, G.inner_symm, G.cross_symm]

theorem energy_diff (f g : α → ℝ) :
    G.energy f g = G.inner f (fun x => g x - G.step g x) := by
  simp only [energy, ← G.inner_step, inner, mul_sub, sum_sub_distrib]

theorem energy_formula (f : α → ℝ) :
    2 * G.energy f f = ∑ x, ∑ y, G.w x y * (f x - f y)^2 := by
  have h : (∑ x, ∑ y, G.w x y * (f x)^2) = G.inner f f := by
    simp only [inner, deg, sum_mul, sq, mul_assoc]
  have k : (∑ x, ∑ y, G.w x y * (f y)^2) = G.inner f f := by
    rw [sum_comm, ← h]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [G.symm x y]
  simp only [show ∀ a b c : ℝ, a * (b-c)^2 = a*b^2 + a*c^2 - 2*(a*b*c) from
    fun a b c => by ring, sum_sub_distrib, sum_add_distrib, ← mul_sum, h, k]
  rw [energy, cross]
  ring

theorem energy_nn (f : α → ℝ) : 0 ≤ G.energy f f := by
  have h := G.energy_formula f
  have h' : 0 ≤ ∑ x, ∑ y, G.w x y * (f x - f y)^2 :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (G.nn x y) (sq_nonneg _)
  linarith

theorem constant_edges (f : α → ℝ) (h : G.energy f f = 0) :
    ∀ x y, 0 < G.w x y → f x = f y := by
  have h' := (G.energy_formula f).symm
  rw [h, mul_zero] at h'
  have hn (x y : α) : 0 ≤ G.w x y * (f x - f y)^2 :=
    mul_nonneg (G.nn x y) (sq_nonneg _)
  intro x y hxy
  have hx := (sum_eq_zero_iff_of_nonneg
    (fun a _ => sum_nonneg fun b _ => hn a b)).mp h' x (mem_univ _)
  have hy := (sum_eq_zero_iff_of_nonneg (fun b _ => hn x b)).mp hx y (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hy).resolve_left hxy.ne'))

def shifted : (α → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun f x := f x - G.step f x + G.total f
  map_add' f g := by
    ext x
    simp only [Pi.add_apply, step, total, mul_add, sum_add_distrib, add_div]
    ring
  map_smul' c f := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, step, total,
      mul_left_comm _ c, ← mul_sum]
    ring

theorem shifted_total (g : α → ℝ) : G.total (G.shifted g) = G.mass * G.total g := by
  change G.total (fun x => g x - G.step g x + G.total g) = _
  have h := G.step_total g
  unfold total at *
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, h, mass, sum_mul]
  ring

theorem shifted_surj (ht : 0 < G.mass) (hc : G.Connected) :
    Function.Surjective G.shifted := by
  apply LinearMap.surjective_of_injective
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm _ bot_le
  intro g hg
  have hh : G.shifted g = 0 := hg
  have hm := G.shifted_total g
  rw [hh, show G.total 0 = 0 by simp [total]] at hm
  have hz := (mul_eq_zero.mp hm.symm).resolve_left ht.ne'
  have hp (x : α) : g x = G.step g x := by
    have k : g x - G.step g x + G.total g = 0 := congrFun hh x
    linarith
  have he : G.energy g g = 0 := by
    rw [G.energy_diff]
    simp [inner, ← hp]
  change g = 0
  ext x
  rcases (G.deg_nn x).eq_or_lt with hx | hx
  · rw [hp]
    simp [step, ← hx]
  have ht' : G.mass * g x = G.total g := by
    rw [mass, sum_mul]
    apply sum_congr rfl
    intro y _
    rcases (G.deg_nn y).eq_or_lt with hy | hy
    · simp [← hy]
    rw [hc g (G.constant_edges g he) x y hx hy]
  exact (mul_eq_zero.mp (ht'.trans hz)).resolve_left ht.ne'

end Graph
end LorentzianMatroidExpansion.Walk
