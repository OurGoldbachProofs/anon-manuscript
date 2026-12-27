import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section
variable {ι : Type*} [Fintype ι] (A : ι → ι → ℝ)

def row (x : ι → ℝ) (i : ι) : ℝ := ∑ j, A i j * x j

def form (x y : ι → ℝ) : ℝ := ∑ i, x i * row A y i

def symmM : Prop := ∀ i j, A i j = A j i

def hyp : Prop := ∀ x y, 0 < form A x x → form A x x * form A y y ≤ form A x y ^ 2

theorem form_comm (hs : symmM A) (x y : ι → ℝ) : form A x y = form A y x := by
  unfold form row
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [hs i j]; ring

theorem row_lin (x y : ι → ℝ) (t : ℝ) (i : ι) :
    row A (fun j => x j - t * y j) i = row A x i - t * row A y i := by
  unfold row
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem form_lin (x y z : ι → ℝ) (t : ℝ) :
    form A (fun i => x i - t * y i) z = form A x z - t * form A y z := by
  unfold form
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem form_expand (hs : symmM A) (x y : ι → ℝ) (t : ℝ) :
    form A (fun i => x i - t * y i) (fun i => x i - t * y i) =
    form A x x - 2 * t * form A x y + t ^ 2 * form A y y := by
  rw [form_lin, form_comm A hs x, form_comm A hs y (fun i => x i - t * y i),
    form_lin, form_lin, form_comm A hs y x]
  ring

/-- A single linear equation cutting out a nonpositive hyperplane suffices. -/
theorem hyp_of_slice (hs : symmM A) (w : ι → ℝ)
    (hn : ∀ x : ι → ℝ, (∑ i, x i * w i) = 0 → form A x x ≤ 0) : hyp A := by
  intro x y hx
  let a := ∑ i, x i * w i
  let b := ∑ i, y i * w i
  have ha : a ≠ 0 := fun e => (not_lt_of_ge (hn x e)) hx
  have hf := hn (fun i => y i - b / a * x i) (by
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change b - b / a * a = 0
    rw [div_mul_cancel₀ _ ha, sub_self])
  rw [form_expand A hs, form_comm A hs y x] at hf
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos hx.le hf,
    sq_nonneg (form A x y - b / a * form A x x)]

theorem form_energy (hs : symmM A) (x : ι → ℝ) :
    (∑ i, ∑ j, A i j * (x i - x j)^2) =
      2 * ((∑ i, x i ^ 2 * row A 1 i) - form A x x) := by
  have e : (∑ i, ∑ j, A i j * x j ^ 2) = ∑ i, x i ^ 2 * row A 1 i := by
    rw [Finset.sum_comm]
    simp only [row, Pi.one_apply, mul_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hs i j, mul_comm]
  calc
    _ = (∑ i, x i ^ 2 * row A 1 i) - 2 * form A x x + ∑ i, ∑ j, A i j * x j ^ 2 := by
      simp only [form, row, Pi.one_apply, mul_one, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [e]; ring

def walk (x : ι → ℝ) (i : ι) : ℝ := row A x i / row A 1 i

theorem row_zero (ha : ∀ i j, 0 ≤ A i j) (x : ι → ℝ) (i : ι)
    (h : row A 1 i = 0) : row A x i = 0 := by
  simp only [row, Pi.one_apply, mul_one] at h
  exact Finset.sum_eq_zero fun j hj => by
    rw [(Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ha i j)).mp h j hj, zero_mul]

theorem walk_row (ha : ∀ i j, 0 ≤ A i j) (x : ι → ℝ) (i : ι) :
    walk A x i * row A 1 i = row A x i := by
  by_cases h : row A 1 i = 0
  · rw [row_zero A ha x i h, h, mul_zero]
  exact div_mul_cancel₀ _ h

theorem walk_mean (hs : symmM A) (ha : ∀ i j, 0 ≤ A i j) (x : ι → ℝ) :
    form A (walk A x) 1 = form A x 1 := by
  rw [form_comm A hs x]
  simp only [form, walk_row A ha, Pi.one_apply, one_mul]

def correct : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := x i - walk A x i + form A x 1
  map_add' x y := by
    funext i
    simp only [walk, form, row, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib,
      add_div]
    ring
  map_smul' t x := by
    funext i
    simp only [walk, form, row, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      mul_assoc, mul_left_comm (A i _) t, ← Finset.mul_sum, mul_div_assoc]
    ring

theorem correct_mean (hs : symmM A) (ha : ∀ i j, 0 ≤ A i j) (x : ι → ℝ) :
    form A (correct A x) 1 = form A x 1 * form A 1 1 := by
  change form A (fun i => x i - walk A x i + form A x 1) 1 = _
  have hw := walk_mean A hs ha x
  simp only [form, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Pi.one_apply, one_mul] at hw ⊢
  rw [hw, sub_self, zero_add, Finset.mul_sum]

def connectedM : Prop :=
  ∀ x : ι → ℝ, (∀ i j, 0 < A i j → x i = x j) →
    ∀ i j, row A 1 i ≠ 0 → row A 1 j ≠ 0 → x i = x j

theorem correct_onto (hs : symmM A) (ha : ∀ i j, 0 ≤ A i j) (hc : connectedM A)
    (hp : 0 < form A 1 1) : Function.Surjective (correct A) := by
  apply LinearMap.injective_iff_surjective.mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hm := correct_mean A hs ha x
  rw [hx, show form A 0 1 = 0 by simp [form]] at hm
  have hz := (mul_eq_zero.mp hm.symm).resolve_right hp.ne'
  have hxw : x = walk A x := by
    funext i
    have e : x i - walk A x i + form A x 1 = 0 := congrFun hx i
    rw [hz, add_zero] at e
    exact sub_eq_zero.mp e
  have eq : (∑ i, x i ^ 2 * row A 1 i) = form A x x := by
    apply Finset.sum_congr rfl
    intro i _
    rw [sq, mul_assoc, ← walk_row A ha x i]
    rw [← hxw]
  have e := form_energy A hs x
  rw [eq, sub_self, mul_zero] at e
  have nl (i j : ι) := mul_nonneg (ha i j) (sq_nonneg (x i - x j))
  have hr := hc x fun i j h => by
    have ei := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => nl i j)).mp e i (Finset.mem_univ _)
    have ej := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => nl i j)).mp ei j (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ej).resolve_left h.ne'))
  funext i
  by_cases hi : row A 1 i = 0
  · rw [hxw]
    simp [walk, hi]
  have hi' : x i * form A 1 1 = form A x 1 := by
    simp only [form, Pi.one_apply, one_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : row A 1 j = 0
    · rw [hj, mul_zero, mul_zero]
    rw [hr i j hi hj]
  exact (mul_eq_zero.mp (hi'.trans hz)).resolve_right hp.ne'

/-- Local-to-global hyperbolicity via the range of the normalized Laplacian. -/
theorem atlas (hs : symmM A) (ha : ∀ i j, 0 ≤ A i j) (hc : connectedM A)
    (hp : 0 < form A 1 1) (hl : ∀ x, form A x x ≤ form A (walk A x) x) : hyp A := by
  apply hyp_of_slice A hs (row A 1)
  intro x hx
  change form A x 1 = 0 at hx
  obtain ⟨y, rfl⟩ := correct_onto A hs ha hc hp x
  rw [correct_mean A hs ha] at hx
  have hz := (mul_eq_zero.mp hx).resolve_right hp.ne'
  have he : correct A y = fun i => y i - 1 * walk A y i := by
    funext i
    change y i - walk A y i + form A y 1 = _
    rw [hz, add_zero, one_mul]
  have hq : (∑ i, walk A y i ^ 2 * row A 1 i) = form A (walk A y) y := by
    exact Finset.sum_congr rfl fun i _ => by rw [sq, mul_assoc, walk_row A ha]
  have hE := form_energy A hs (walk A y)
  rw [hq] at hE
  have hn : 0 ≤ ∑ i, ∑ j, A i j * (walk A y i - walk A y j)^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (ha i j) (sq_nonneg _)
  rw [he, form_expand A hs, form_comm A hs y (walk A y)]
  linarith only [hl y, hn, hE]

end
end PosetBalanceOneThird
