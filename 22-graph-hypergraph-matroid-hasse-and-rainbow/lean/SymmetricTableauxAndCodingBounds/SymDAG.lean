module

public import SymmetricTableauxAndCodingBounds.SymSwitch

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Paths

open Finset
open scoped Classical
variable {V I R : Type*} [LinearOrder V] [CommRing R]

/-- In topological order the vertices of a path determine its edges. -/
def link (p : Finset V) (x y : V) : Prop :=
  x ∈ p ∧ y ∈ p ∧ x < y ∧ ∀ z, x < z → z < y → z ∉ p

def source (a : V) (p : Finset V) : Prop := a ∈ p ∧ ∀ x ∈ p, a ≤ x
def sink (a : V) (p : Finset V) : Prop := a ∈ p ∧ ∀ x ∈ p, x ≤ a

def joinAt (v : V) (p q : Finset V) := (p.filter (· ≤ v)) ∪ (q.filter (v < ·))

variable {p q : Finset V} {v x y : V}

lemma left_mem (h : x ≤ v) : x ∈ joinAt v p q ↔ x ∈ p := by
  simp [joinAt, h, not_lt.mpr h]

lemma join_source (hp : v ∈ p) : source x (joinAt v p q) ↔ source x p := by
  simp only [source, joinAt, mem_union, mem_filter]
  grind

lemma join_sink (hp : v ∈ p) (hq : v ∈ q) : sink x (joinAt v p q) ↔ sink x q := by
  simp only [sink, joinAt, mem_union, mem_filter]
  grind

lemma join_link_left (h : x < v) (hp : v ∈ p) : link (joinAt v p q) x y ↔ link p x y := by
  simp only [link, joinAt, mem_union, mem_filter]
  grind

lemma join_link_right (h : v ≤ x) (hp : v ∈ p) (hq : v ∈ q) :
    link (joinAt v p q) x y ↔ link q x y := by
  simp only [link, joinAt, mem_union, mem_filter]
  grind

variable [Fintype V]

def pathProduct (W : V → V → R) (p : Finset V) :=
  ∏ x, ∏ y, if link p x y then W x y else 1

def pathWeight (W : V → V → R) (a b : V) (p : Finset V) : R :=
  if source a p ∧ sink b p then pathProduct W p else 0

lemma join_product (W : V → V → R) (hp : v ∈ p) (hq : v ∈ q) :
    pathProduct W (joinAt v p q) * pathProduct W (joinAt v q p) =
    pathProduct W p * pathProduct W q := by
  unfold pathProduct
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  rcases lt_or_ge x v with h | h
  · simp only [join_link_left h hp, join_link_left h hq]
  · simp only [join_link_right h hp hq, join_link_right h hq hp]
    exact mul_comm _ _

def orderedSwitch (W : V → V → R) (A B : I → V) :
    Switch (fun u p => u ∈ p) (fun i j => pathWeight W (A i) (B j)) where
  cut := joinAt
  before := fun _ _ _ h => left_mem h
  twice := by
    intro v p q hp hq
    ext u
    by_cases h : u ≤ v
    · rw [left_mem h, left_mem h]
    · simp [joinAt, h, lt_of_not_ge h]
  factor := by
    intro v p q hp hq a b c d
    simp only [pathWeight, join_source hp, join_source hq, join_sink hp hq, join_sink hq hp]
    by_cases h : source (A a) p <;> by_cases g : source (A b) q <;>
      by_cases k : sink (B c) p <;> by_cases l : sink (B d) q <;>
      simp [h, g, k, l, join_product W hp hq]

def pathMatrix (W : V → V → R) (A B : I → V) : Matrix I I R :=
  Matrix.of fun i j => ∑ p, pathWeight W (A i) (B j) p

/-- Lindström–Gessel–Viennot for any topologically numbered DAG. -/
theorem determinant_paths [Fintype I] [DecidableEq I] (W : V → V → R) (A B : I → V) :
    (pathMatrix W A B).det =
      ∑ s : System I (Finset V) with avoids (fun v p => v ∈ p) univ s,
        signed (fun i j => pathWeight W (A i) (B j)) s :=
  lgv (orderedSwitch W A B)

lemma singleton_weight (W : V → V → R) (a : V) : pathWeight W a a {a} = 1 := by
  have no (x y : V) : ¬link {a} x y := by
    rintro ⟨hx,hy,h,_⟩
    simp only [mem_singleton] at hx hy
    exact h.ne (hx.trans hy.symm)
  simp [pathWeight, source, sink, pathProduct, no]

lemma empty_weight (W : V → V → R) (a b : V) : pathWeight W a b ∅ = 0 := by
  simp [pathWeight, source]

lemma diagonal_paths (W : V → V → R) (a : V) : (∑ p, pathWeight W a a p) = 1 := by
  rw [sum_eq_single_of_mem {a} (mem_univ _), singleton_weight]
  intro p _ hp
  unfold pathWeight
  apply ite_eq_right
  rintro ⟨⟨ha,l⟩,_,r⟩
  apply hp
  exact eq_singleton_iff_unique_mem.mpr ⟨ha, fun x h => le_antisymm (r x h) (l x h)⟩

theorem reversed_terminals :
    (pathMatrix (fun _ _ : Fin 2 => (1 : ℤ)) id ![1,0]).det = -1 := by
  have no (p : Finset (Fin 2)) : pathWeight (fun _ _ => (1 : ℤ)) 1 0 p = 0 := by
    unfold pathWeight
    apply ite_eq_right
    rintro ⟨⟨_,h⟩,g,_⟩
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) (h _ g)
  simp [Matrix.det_fin_two, pathMatrix, no, diagonal_paths]

end SymmetricTableauxAndCodingBounds.Paths
