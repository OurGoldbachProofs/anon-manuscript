import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

def gap (a b : ℕ) : ℕ := a - b + (b - a)

theorem gap_comm (a b : ℕ) : gap a b = gap b a := Nat.add_comm _ _

theorem gap_pos {a b : ℕ} : 0 < gap a b ↔ a ≠ b := by unfold gap; omega

theorem gap_bound {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n) : gap a b ≤ n := by
  unfold gap
  omega

theorem gap_of_le {a b : ℕ} (h : a ≤ b) : gap a b = b - a := by unfold gap; omega

def Same {V : Type} (x y u v : V) : Prop := x = u ∧ y = v ∨ x = v ∧ y = u

def Covers {V : Type} (G : SimpleGraph V) (m : ℕ) (f : V → ℕ) : Prop :=
  ∀ d, 1 ≤ d → d ≤ m → ∃ x y, G.Adj x y ∧ gap (f x) (f y) = d

def Distinct {V : Type} (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ ⦃x y u v⦄, G.Adj x y → G.Adj u v → gap (f x) (f y) = gap (f u) (f v) → Same x y u v

structure IsGraceful {V : Type} (G : SimpleGraph V) (m : ℕ) (f : V → ℕ) : Prop where
  bound : ∀ x, f x ≤ m
  inj : Function.Injective f
  covers : Covers G m f
  unique : Distinct G f

def Crosses {V : Type} (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → (f x ≤ k ∧ k < f y) ∨ (f y ≤ k ∧ k < f x)

structure IsAlpha {V : Type} (G : SimpleGraph V) (m k : ℕ) (f : V → ℕ) : Prop
    extends IsGraceful G m f where
  cut : k ≤ m
  cross : Crosses G k f

def Graceful {V : Type} (G : SimpleGraph V) (m : ℕ) : Prop := ∃ f, IsGraceful G m f

def Alpha {V : Type} (G : SimpleGraph V) (m : ℕ) : Prop := ∃ k f, IsAlpha G m k f

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

theorem IsGraceful.positive (h : IsGraceful G m f) {x y : V} (e : G.Adj x y) :
    0 < gap (f x) (f y) := gap_pos.mpr (h.inj.ne e.ne)

theorem IsGraceful.oriented (h : IsGraceful G m f) {d : ℕ} (p : 1 ≤ d) (q : d ≤ m) :
    ∃ x y, G.Adj x y ∧ f x + d = f y := by
  obtain ⟨x,y,e,r⟩ := h.covers d p q
  unfold gap at r
  rcases le_total (f x) (f y) with a | a
  · exact ⟨x,y,e,by omega⟩
  · exact ⟨y,x,e.symm,by omega⟩

theorem IsGraceful.extremes (h : IsGraceful G m f) (p : 0 < m) :
    ∃ x y, G.Adj x y ∧ f x = 0 ∧ f y = m := by
  obtain ⟨x,y,e,r⟩ := h.oriented p (le_refl _)
  have := h.bound y
  exact ⟨x,y,e,by omega,by omega⟩

theorem Alpha.graceful (h : Alpha G m) : Graceful G m := by
  obtain ⟨_,g,t⟩ := h
  exact ⟨g,t.toIsGraceful⟩

end GracefulTreeLabelingAndDecompositions
