module
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.RelIso.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdf

/-- A comparison of two Selmer spaces after quotienting by the common
local conditions. The statement here is purely numerical. -/
structure Law (old new a b w t : ℕ) : Prop where
  balance : old + b = new + a
  bound : a + b ≤ w
  fresh : t ≤ b
  parity : (a+b)%2 = w%2

variable {n m a b t d e : ℕ}

theorem two_pairs_cut (h : Law n m a b 5 2) (ha : 3 ≤ a) :
    a = 3 ∧ b = 2 ∧ m+1 = n := by
  obtain ⟨_,_,_,_⟩ := h
  omega

theorem two_pairs_growth (h : Law n m 2 b 5 2) : b = 3 ∧ m = n+1 := by
  obtain ⟨_,_,_,_⟩ := h
  omega

theorem stationary (h : Law n m 2 b 4 t) (ht : 1 ≤ t) : b = 2 ∧ m = n := by
  obtain ⟨_,_,_,_⟩ := h
  omega

theorem four_cut (h : Law n m a b 4 1) (ha : 3 ≤ a) :
    a = 3 ∧ b = 1 ∧ m+2 = n := by
  obtain ⟨_,_,_,_⟩ := h
  omega

theorem four_choice (h : Law n m 2 b 5 1) :
    (b = 1 ∧ m+1 = n) ∨ (b = 3 ∧ m = n+1) := by
  obtain ⟨_,_,_,_⟩ := h
  omega

/-- The two counters are the number of extra classes and the rank of
restriction modulo the fixed vectors. -/
def drop (n d m e : ℕ) : Prop := m < n ∧ d + m ≤ e + n

theorem consume (h : drop n d m e) : m < n ∧ m - e ≤ n - d := by
  unfold drop at h
  omega

theorem replacement {l f : ℕ}
    (grow : Law n m 2 3 5 1) (gain : d+1 ≤ e)
    (cut : Law m l 3 1 4 1) (loss : e ≤ f+2) : drop n d l f := by
  have := grow.balance
  have := cut.balance
  unfold drop
  omega

theorem klein_progress {l f j g : ℕ}
    (grow : Law n m 2 3 5 1) (gain : d+1 ≤ e)
    (move : Law m l 2 2 4 1) (save : e ≤ f)
    (cut : Law l j 3 1 4 1) (loss : f ≤ g+2) : drop n d j g := by
  have := grow.balance
  have := move.balance
  have := cut.balance
  unfold drop
  omega

theorem twin (h : Law n m a b 8 t) (hit : t < a)
    (newRank : b ≤ e+t) (hn : 0 < n) : m-e < n := by
  have := h.balance
  omega

/-- Numerical induction with a potentially growing first step. -/
theorem exhaustion {X : Type} (size visible : X → ℕ) (R : X → X → Prop)
    (one : ∀ x, 0 < visible x → ∃ y, R x y ∧
      drop (size x) (visible x) (size y) (visible y))
    (two : ∀ x, 0 < size x → visible x = 0 → ∃ y, R x y ∧
      size y - visible y < size x) (x : X) :
    ∃ y, Relation.ReflTransGen R x y ∧ size y = 0 := by
  by_cases h : size x = 0
  · exact ⟨x,.refl,h⟩
  obtain ⟨z,hz,lt⟩ : ∃ y, R x y ∧
      Prod.Lex (· < ·) (· < ·) (size y - visible y, size y) (size x - visible x, size x) := by
    by_cases b : visible x = 0
    · obtain ⟨y,r,e⟩ := two x (Nat.pos_of_ne_zero h) b
      exact ⟨y,r,Prod.Lex.left _ _ (by simpa [b] using e)⟩
    obtain ⟨y,r,e⟩ := one x (Nat.pos_of_ne_zero b)
    obtain ⟨l,u⟩ := consume e
    refine ⟨y,r,?_⟩
    rcases u.eq_or_lt with q|q
    · rw [q]
      exact Prod.Lex.right _ l
    exact Prod.Lex.left _ _ q
  obtain ⟨y,hy,zero⟩ := exhaustion size visible R one two z
  exact ⟨y,.head hz hy,zero⟩
termination_by (size x - visible x, size x)
decreasing_by exact lt

end Qdf
