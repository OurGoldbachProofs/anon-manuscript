import Mathlib.Data.Nat.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

variable {P : Type}

/-- The caller supplies a field and its Dedekind zero statement. -/
def GRH {F : Type} (zerosOnLine : F → Prop) (L : F) : Prop := zerosOnLine L

def ShortIdealWindow (norm : P → ℕ) (frobenius : P → Prop) (X : ℕ) : Prop :=
  ∃ p, X < 2*norm p ∧ norm p ≤ X ∧ frobenius p

/-- Outward-rounded endpoint estimates. The two integers count weighted
prime powers after class normalization and rounding down. -/
def ChebotarevIdealWindow (grh : Prop) (X error low high : ℕ) : Prop :=
  grh → X ≤ high + 13*error ∧ 2*low ≤ X + 26*error

def PrimePowers (norm : P → ℕ) (C : P → Prop) (X error low high : ℕ) : Prop :=
  (∀ p, X < 2*norm p → norm p ≤ X → ¬C p) → high ≤ low + 2*error

theorem short_ideal {norm : P → ℕ} {C : P → Prop}
    {G : Prop} {X n L U low high : ℕ} (g : G) (pos : 0 < X)
    (root : U*U ≤ X) (size : (64*(n*L^2))^2 ≤ X)
    (gm : ChebotarevIdealWindow G X (n*L^2*U) low high)
    (pp : PrimePowers norm C X (n*L^2*U) low high) :
    ShortIdealWindow norm C X := by
  have key : 64*(n*L^2*U) ≤ X := by
    rw [← Nat.mul_assoc]
    by_cases h : U ≤ 64*(n*L^2)
    · rw [Nat.pow_two] at size
      exact Nat.le_trans (Nat.mul_le_mul_left _ h) size
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) root
  obtain ⟨a,b⟩ := gm g
  apply Classical.byContradiction
  intro none
  have := pp fun p hp hq hC => none ⟨p,hp,hq,hC⟩
  omega

theorem degree_bound (d h s u : ℕ) :
    (d*h)*2^(s+u) = d*(h*2^s)*2^u := by
  rw [Nat.pow_add,← Nat.mul_assoc, Nat.mul_assoc d h]

theorem compatible {A B : P → Prop} {norm : P → ℕ} {X : ℕ}
    (h : ShortIdealWindow norm A X) (inc : ∀ p, A p → B p) :
    ShortIdealWindow norm B X := by
  obtain ⟨p,a,b,c⟩ := h
  exact ⟨p,a,b,inc p c⟩

end HigherOrderTwists
