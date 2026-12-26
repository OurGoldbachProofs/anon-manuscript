import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace DigitalColumns

def value : List ℕ → List ℕ → ℕ
  | d :: ds, a :: xs => a + d * value ds xs
  | _, _ => 0

def valid : List ℕ → List ℕ → Prop
  | [], [] => True
  | d :: ds, a :: xs => a < d ∧ valid ds xs
  | _, _ => False

theorem bound {ds xs : List ℕ} (h : valid ds xs) : value ds xs < ds.prod := by
  induction ds generalizing xs with
  | nil => simp [value]
  | cons d ds ih =>
    cases xs with
    | nil => exact False.elim h
    | cons a xs =>
      obtain ⟨ha,hx⟩ := (show a < d ∧ valid ds xs from h)
      have ht := Nat.mul_le_mul_left d (Nat.succ_le_of_lt (ih hx))
      rw [Nat.mul_succ] at ht
      rw [value, List.prod_cons]
      omega

theorem injective {ds xs ys : List ℕ} (hx : valid ds xs) (hy : valid ds ys)
    (he : value ds xs = value ds ys) : xs = ys := by
  induction ds generalizing xs ys with
  | nil => cases xs <;> cases ys <;> simp_all [valid]
  | cons d ds ih =>
    cases xs with
    | nil => exact False.elim hx
    | cons a xs =>
      cases ys with
      | nil => exact False.elim hy
      | cons b ys =>
        obtain ⟨ha,hx⟩ := (show a < d ∧ valid ds xs from hx)
        obtain ⟨hb,hyt⟩ := (show b < d ∧ valid ds ys from hy)
        rw [value, value] at he
        have hab := congrArg (· % d) he
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
        subst b
        exact congrArg (a :: ·) (ih hx hyt (Nat.eq_of_mul_eq_mul_left
          (by omega : 0 < d) (Nat.add_left_cancel he)))

open Finset

theorem highCount {ds : List ℕ} {s : Finset (List ℕ)} (h : ∀ x ∈ s, valid ds x)
    (L : ℕ) : (s.filter (fun x => ds.prod ≤ value ds x + L)).card ≤ L := by
  refine (card_le_card_of_injOn (t := Ico (ds.prod - L) ds.prod) (value ds) ?_ ?_).trans ?_
  · intro x hx
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    exact mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hl, bound (h x hx)⟩
  · intro x hx y hy he
    exact injective (h x (mem_filter.mp hx).1) (h y (mem_filter.mp hy).1) he
  · rw [Nat.card_Ico]
    omega

theorem badCount {ds : List ℕ} {s : Finset (List ℕ)}
    (h : ∀ x ∈ s, valid ds x ∧ valid ds.reverse x.reverse) (L : ℕ) :
    (s.filter (fun x => ds.prod ≤ value ds x + L ∨
      ds.prod ≤ value ds.reverse x.reverse + L)).card ≤ 2 * L := by
  let a := s.filter (fun x => ds.prod ≤ value ds x + L)
  let b := s.filter (fun x => ds.prod ≤ value ds.reverse x.reverse + L)
  have ha : a.card ≤ L := highCount (fun x hx => (h x hx).1) L
  have hb : b.card ≤ L := by
    refine (card_le_card_of_injOn (t := Ico (ds.prod - L) ds.prod)
      (fun x => value ds.reverse x.reverse) ?_ ?_).trans ?_
    · intro x hx
      obtain ⟨hx,hl⟩ := mem_filter.mp hx
      have hu := bound (h x hx).2
      rw [List.prod_reverse] at hu
      exact mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hl, hu⟩
    · intro x hx y hy he
      have eq := injective (h x (mem_filter.mp hx).1).2 (h y (mem_filter.mp hy).1).2 he
      simpa using congrArg List.reverse eq
    · rw [Nat.card_Ico]
      omega
  refine (card_le_card ?_).trans ((card_union_le a b).trans (by omega))
  intro x hx
  obtain ⟨hx,hl⟩ := mem_filter.mp hx
  exact mem_union.mpr (hl.imp (fun h₁ => mem_filter.mpr ⟨hx,h₁⟩)
    (fun h₂ => mem_filter.mpr ⟨hx,h₂⟩))

/-- A reduction consumes weight c and produces weight b. -/
inductive Reduction : ℕ → ℕ → Prop
  | stop (x : ℕ) : Reduction x x
  | step {a b c y : ℕ} (h : b ≤ c) (tail : Reduction (a + b) y) : Reduction (a + c) y

theorem noBoundary {x y extra L n : ℕ} (hx : x + L < n) (he : extra ≤ L)
    (r : Reduction (x + extra) y) : y < n := by
  have aux : ∀ {a b}, Reduction a b → b ≤ a := by
    intro a b hr
    induction hr with
    | stop => exact le_rfl
    | step h _ ih => exact ih.trans (Nat.add_le_add_left h _)
  exact (aux r).trans_lt ((Nat.add_le_add_left he _).trans_lt hx)

/-- A bin contains b adjacent positions of the same weight. Each of
the n trailing bins contributes at most b(d-1) digits. -/
def suffixWeight (d b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b * (d-1) * 2^n + suffixWeight d b n

theorem suffixFormula (d b n : ℕ) :
    suffixWeight d b n + b * (d-1) = b * (d-1) * 2^n := by
  induction n with
  | zero => simp [suffixWeight]
  | succ n ih =>
    rw [suffixWeight, add_assoc, ih, pow_succ]
    ring

/-- After u+1 empty bins, the first nonempty bin has weight at most
2^(n-1) while the leftmost bin has weight 2^(u+n). -/
theorem zeroBlock {d b u n w extra y : ℕ} (hd : 2 ≤ d) (hb : b ≤ 2^u)
    (hw : w ≤ suffixWeight d b n) (he : extra < 2^(u+n))
    (r : Reduction (w + extra) y) : y < d * 2^(u+n) := by
  have hf := suffixFormula d b n
  have hm := Nat.mul_le_mul_right (2^n) (Nat.mul_le_mul_right (d-1) hb)
  have eq : d * 2^(u+n) = 2^u * (d-1) * 2^n + 2^(u+n) := by
    calc
      _ = ((d-1)+1) * 2^(u+n) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
      _ = _ := by rw [pow_add]; ring
  exact noBoundary (L := extra) (by omega) le_rfl r

/-- Moving back at most b positions costs at most one bin. -/
theorem previousBin {i j b : ℕ} (hb : 0 < b) (hij : j ≤ i + b) :
    j / b ≤ i / b + 1 := by
  have h : j / b ≤ (i + b) / b := Nat.div_le_div_right hij
  rwa [Nat.add_div_right _ hb] at h

theorem jumpWeight {i j b n d : ℕ} (hb : 0 < b) (hd : 2 ≤ d)
    (hij : j ≤ i + b) : 2^(n-i/b) ≤ d * 2^(n-j/b) := by
  have h := previousBin hb hij
  calc
    _ ≤ (2:ℕ)^(n-j/b+1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ d * 2^(n-j/b) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hd

/-- In the alternating case a nonlinear backward term sits inside a bin. -/
theorem nonlinearWeight {j n m d : ℕ} (hj : j % 2 = 1) (hm : m < d) :
    m * 2^(n-(j-1)/2) ≤ d * 2^(n-j/2) := by
  rw [show (j-1)/2 = j/2 by omega]
  exact Nat.mul_le_mul_right _ hm.le

/-- A column independent of the boundary can be evaluated with a different
boundary on every row. The other columns retain the original values. -/
theorem replaceColumns {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A C : Matrix ι ι R) (G : Finset ι) (g : ι → R)
    (h : ∀ i j, j ∈ G → ∑ k, A i k * C k j = g i * A i j) :
    A * Matrix.of (fun k j => if j ∈ G then C k j else if k = j then 1 else 0) =
      Matrix.of (fun i j => if j ∈ G then g i * A i j else A i j) := by
  ext i j
  by_cases hj : j ∈ G
  · simpa only [Matrix.mul_apply, Matrix.of_apply, ite_eq_left hj] using h i j hj
  · simp [Matrix.mul_apply, hj]

#print axioms bound
#print axioms injective
#print axioms highCount
#print axioms badCount
#print axioms noBoundary
#print axioms suffixFormula
#print axioms zeroBlock
#print axioms previousBin
#print axioms jumpWeight
#print axioms nonlinearWeight
#print axioms replaceColumns
end DigitalColumns
