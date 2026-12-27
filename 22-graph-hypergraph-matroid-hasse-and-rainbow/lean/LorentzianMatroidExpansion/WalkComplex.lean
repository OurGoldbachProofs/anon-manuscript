module
public import LorentzianMatroidExpansion.WalkCascade
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace LorentzianMatroidExpansion.Walk

section
variable {α : Type*} [Fintype α]

/-- Face masses of a pure rank-r weighted simplicial complex.
Extend by zero on nonfaces. Only cardinalities at most r are used. -/
structure FaceWeights (α : Type*) [Fintype α] [DecidableEq α] (r : ℕ) where
  w : Finset α → ℝ
  nn : ∀ s, 0 ≤ w s
  root : 0 < w ∅
  balance : ∀ s, s.card < r →
    ∑ x with x ∉ s, w (insert x s) = ((r - s.card : ℕ) : ℝ) * w s

namespace FaceWeights
variable [DecidableEq α] {r : ℕ} (W : FaceWeights α r)

def ordered (s : List α) :=
  if s.Nodup then W.w s.toFinset / (r.descFactorial s.length * W.w ∅) else 0

theorem sum_ordered (s : List α) (hs : s.length < r) :
    ∑ x, W.ordered (x :: s) = W.ordered s := by
  by_cases hn : s.Nodup
  · have hb := W.balance s.toFinset (by rwa [List.toFinset_card_of_nodup hn])
    rw [List.toFinset_card_of_nodup hn] at hb
    have he : (∑ x, W.ordered (x :: s)) =
        (∑ x with x ∉ s.toFinset, W.w (insert x s.toFinset)) /
          ((r.descFactorial (s.length+1) : ℝ) * W.w ∅) := by
      rw [sum_filter, sum_div]
      apply sum_congr rfl
      intro x _
      simp [ordered, hn, ite_div]
    have hpos : 0 < ((r-s.length : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hs
    rw [he, hb, ordered, ite_eq_left hn, Nat.descFactorial_succ, Nat.cast_mul, mul_assoc]
    exact mul_div_mul_left _ _ hpos.ne'
  simp [ordered, hn]

/-- The falling factorial turns the usual descending law into ordered marginalization. -/
def law : Law α r where
  w := W.ordered
  nn s := by
    unfold ordered
    split
    · exact div_nonneg (W.nn _) (mul_nonneg (by positivity) W.root.le)
    exact le_rfl
  perm {s t} h := by
    have he : s.toFinset = t.toFinset := by
      ext x
      simp [h.mem_iff]
    simp only [ordered, he, h.nodup_iff, h.length_eq]
  root := by simp [ordered, W.root.ne']
  balance := W.sum_ordered

theorem degree (s : List α) (hs : s.length + 2 ≤ r) (hn : s.Nodup) (x : α) :
    (W.law.graph s).deg x =
      if x ∈ s.toFinset then 0 else
      W.w (insert x s.toFinset) / ((r.descFactorial (s.length+1) : ℝ) * W.w ∅) := by
  rw [W.law.degree s hs]
  by_cases hx : x ∈ s <;> simp [law, ordered, hn, hx]

theorem edge (s : List α) (hn : s.Nodup) (x y : α) :
    (W.law.graph s).w x y =
      if y ≠ x ∧ y ∉ s.toFinset ∧ x ∉ s.toFinset then
        W.w (insert y (insert x s.toFinset)) / ((r.descFactorial (s.length+2) : ℝ) * W.w ∅)
      else 0 := by
  simp [Law.graph, law, ordered, hn, and_assoc]

theorem cascade {a : ℝ} (hc : W.law.Connected) (ht : W.law.Top a)
    (k : ℕ) (ha : ((k : ℝ) + 1) * a < 1) (s : List α) (hs : s.length + 2 + k = r) :
    (W.law.graph s).Spectral (a / (1 - k * a)) :=
  W.law.cascade hc ht k ha s hs

end FaceWeights
end

variable {α : Type*}
/-- A nonempty family of equally sized facets with arbitrary positive masses. -/
structure Facets (α : Type*) (r : ℕ) where
  family : Finset (Finset α)
  nonempty : family.Nonempty
  pure : ∀ s ∈ family, s.card = r
  weight : Finset α → ℝ
  pos : ∀ s ∈ family, 0 < weight s

namespace Facets
variable [DecidableEq α] {r : ℕ} (X : Facets α r)

def mass (s : Finset α) := ∑ t ∈ X.family, if s ⊆ t then X.weight t else 0

theorem top_mass (s : Finset α) (hs : s.card = r) :
    X.mass s = if s ∈ X.family then X.weight s else 0 := by
  have h (t : Finset α) (ht : t ∈ X.family) : s ⊆ t ↔ s = t :=
    ⟨fun k => eq_of_subset_of_card_le k (by rw [X.pure t ht, hs]), fun k => k ▸ Subset.rfl⟩
  calc
    _ = ∑ t ∈ X.family, if s = t then X.weight t else 0 := by
      apply sum_congr rfl
      intro t ht
      simp only [h t ht]
    _ = _ := by simp

variable [Fintype α]

theorem balance (s : Finset α) :
    ∑ x with x ∉ s, X.mass (insert x s) = ((r - s.card : ℕ) : ℝ) * X.mass s := by
  unfold mass
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro t ht
  by_cases h : s ⊆ t
  · simp only [insert_subset_iff, h, and_true, ↓reduceIte]
    rw [← sum_filter]
    have he : ((univ.filter fun x => x ∉ s).filter fun x => x ∈ t) = t \ s := by
      ext x
      simp [and_comm]
    rw [he, sum_const, card_sdiff_of_subset h, X.pure t ht, nsmul_eq_mul]
  simp [insert_subset_iff, h]

def faces : FaceWeights α r where
  w := X.mass
  nn s := sum_nonneg fun t ht => by split; exact (X.pos t ht).le; exact le_rfl
  root := by
    simp only [mass, empty_subset, ↓reduceIte]
    exact sum_pos X.pos X.nonempty
  balance s _ := X.balance s

theorem ordered_mass (s : List α) (hs : s.length = r) (hn : s.Nodup) :
    X.faces.law.w s = (if s.toFinset ∈ X.family then X.weight s.toFinset else 0) /
      ((r.factorial : ℝ) * ∑ t ∈ X.family, X.weight t) := by
  have he : X.mass ∅ = ∑ t ∈ X.family, X.weight t := by simp [mass]
  simp only [FaceWeights.law, FaceWeights.ordered, faces, hn, ↓reduceIte,
    X.top_mass _ ((List.toFinset_card_of_nodup hn).trans hs), hs, Nat.descFactorial_self, he]

end Facets
end LorentzianMatroidExpansion.Walk
