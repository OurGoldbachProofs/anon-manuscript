module
public import LorentzianMatroidExpansion.Inertia
public import Mathlib.Data.Fintype.Option

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

variable {I C : Type}

section Gram
variable [Fintype I]

theorem outer_square (w x : Vec I) :
    form (fun i j => w i * w j) x x = (∑ i, w i * x i)^2 := by
  simp only [form, sq, sum_mul, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem gram_squares (s : Finset C) (v : C → Vec I) (x : Vec I) :
    form (fun i j => ∑ t ∈ s, v t i * v t j) x x =
      ∑ t ∈ s, (∑ i, v t i * x i)^2 := by
  simp_rw [← outer_square]
  unfold form
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

/-- A rank-one matrix minus a Gram matrix and a nonnegative rank-one correction
has at most one positive direction. -/
theorem one_gram_deficit {A : Kernel I} (h : Symm A) (w : Vec I) (s : Finset C)
    (v : C → Vec I) (z : Vec I) (d : ℝ) (hd : 0 ≤ d)
    (eq : ∀ i j, A i j = w i * w j - (∑ t ∈ s, v t i * v t j) - d * (z i * z j)) :
    OnePos A := by
  apply one_domination h w
  intro x
  have hx : form A x x = form (fun i j => w i * w j) x x -
      form (fun i j => ∑ t ∈ s, v t i * v t j) x x -
      form (fun i j => d * (z i * z j)) x x := by
    simp only [form, eq, sub_mul, sum_sub_distrib]
  rw [hx, outer_square, gram_squares, form_mul, outer_square]
  exact (sub_le_self _ (mul_nonneg hd (sq_nonneg _))).trans
    (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _))

end Gram

section Multipartite
variable [DecidableEq I] [DecidableEq C]

/-- Complete multipartite off the homogenizing coordinate. -/
def cappedGraph (s : Finset I) (c : I → C) (k : ℕ) : Kernel (Option I)
  | none, none => k * ((k:ℝ) - 1)
  | some i, none => if i ∈ s then (k:ℝ) - 1 else 0
  | none, some j => if j ∈ s then (k:ℝ) - 1 else 0
  | some i, some j => if i ∈ s ∧ j ∈ s ∧ c i ≠ c j then 1 else 0

def capColumn (s : Finset I) (c : I → C) (t : C) : Vec (Option I)
  | none => 1
  | some i => if i ∈ s then (if c i = t then 1 else 0) else 0

def capRow (s : Finset I) (k : ℕ) : Vec (Option I)
  | none => k
  | some i => if i ∈ s then 1 else 0

theorem capColumnSum (s : Finset I) (c : I → C) (i : I) :
    ∑ t ∈ s.image c, capColumn s c t (some i) = if i ∈ s then 1 else 0 := by
  by_cases hi : i ∈ s
  · simp [capColumn, hi, mem_image_of_mem c hi]
  · simp [capColumn, hi]

theorem capColumnCross (s : Finset I) (c : I → C) (i j : I) :
    ∑ t ∈ s.image c, capColumn s c t (some i) * capColumn s c t (some j) =
      if i ∈ s ∧ j ∈ s ∧ c i = c j then 1 else 0 := by
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp only [capColumn, hi, hj, ↓reduceIte, ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq]
      simp [mem_image_of_mem c hi, eq_comm]
    · simp [capColumn, hj]
  · simp [capColumn, hi]

theorem cappedGram (s : Finset I) (c : I → C) (k : ℕ) (i j : Option I) :
    cappedGraph s c k i j =
    capRow s k i * capRow s k j - (∑ t ∈ s.image c, capColumn s c t i * capColumn s c t j) -
    ((k:ℝ) - (s.image c).card) * (point none i * point none j) := by
  cases i with
  | none =>
    cases j with
    | none =>
      simp [cappedGraph, capRow, capColumn, point]
      ring
    | some j =>
      simp only [show ∀ t, capColumn s c t none = 1 from fun _ => rfl, one_mul]
      rw [capColumnSum]
      by_cases hj : j ∈ s <;> simp [cappedGraph, capRow, point, hj]
  | some i =>
    cases j with
    | none =>
      simp only [show ∀ t, capColumn s c t none = 1 from fun _ => rfl, mul_one]
      rw [capColumnSum]
      by_cases hi : i ∈ s <;> simp [cappedGraph, capRow, point, hi]
    | some j =>
      rw [capColumnCross]
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> by_cases h : c i = c j <;>
        simp [cappedGraph, capRow, point, hi, hj, h]

theorem cappedOne [Fintype I] (s : Finset I) (c : I → C) (k : ℕ)
    (h : (s.image c).card ≤ k) : OnePos (cappedGraph s c k) := by
  refine one_gram_deficit ?_ (capRow s k) (s.image c) (capColumn s c) (point none)
    ((k:ℝ) - (s.image c).card) (sub_nonneg.mpr (by exact_mod_cast h)) (cappedGram s c k)
  intro i j
  rw [cappedGram, cappedGram]
  simp only [mul_comm]

end Multipartite

end LorentzianMatroidExpansion
