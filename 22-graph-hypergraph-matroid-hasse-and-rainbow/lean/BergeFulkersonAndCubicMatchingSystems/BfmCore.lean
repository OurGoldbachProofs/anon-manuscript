import Mathlib.Data.Fin.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

abbrev Star (E : Type) := E × E × E

variable {E V : Type}

/-- A vertex is incident with just one selected edge. -/
def One (m : E → Bool) (s : Star E) : Prop :=
  (m s.1).toNat + (m s.2.1).toNat + (m s.2.2).toNat = 1

def Perfect (g : V → Star E) (m : E → Bool) : Prop := ∀ v, One m (g v)

def Twice (M : Fin 6 → E → Bool) (e : E) : Prop :=
  (M 0 e).toNat + (M 1 e).toNat + (M 2 e).toNat + (M 3 e).toNat +
    (M 4 e).toNat + (M 5 e).toNat = 2

def BF (g : V → Star E) : Prop :=
  ∃ M : Fin 6 → E → Bool, (∀ i, Perfect g (M i)) ∧ ∀ e, Twice M e

def Cover (k : Nat) (g : V → Star E) : Prop :=
  ∃ M : Fin k → E → Bool, (∀ i, Perfect g (M i)) ∧ ∀ e, ∃ i, M i e = true

abbrev Five (g : V → Star E) := Cover 5 g

def FR (g : V → Star E) : Prop :=
  ∃ a b c : E → Bool, Perfect g a ∧ Perfect g b ∧ Perfect g c ∧
    ∀ e, ¬(a e = true ∧ b e = true ∧ c e = true)

theorem bfFive {g : V → Star E} : BF g → Five g := by
  rintro ⟨M, h, t⟩
  refine ⟨fun i => M i.castSucc, fun i => h i.castSucc, fun e => ?_⟩
  by_contra hn
  have f (i : Fin 5) : M i.castSucc e = false :=
    Bool.eq_false_iff.mpr fun he => hn ⟨i, he⟩
  have a := t e
  unfold Twice at a
  have z : M 0 e = false := f 0
  have b : M 1 e = false := f 1
  have c : M 2 e = false := f 2
  have d : M 3 e = false := f 3
  have j : M 4 e = false := f 4
  rw [z, b, c, d, j] at a
  cases hx : M 5 e <;> rw [hx] at a <;> contradiction

theorem bfFR {g : V → Star E} : BF g → FR g := by
  rintro ⟨M, h, t⟩
  refine ⟨M 0, M 1, M 2, h _, h _, h _, fun e he => ?_⟩
  have a := t e
  unfold Twice at a
  rw [he.1, he.2.1, he.2.2] at a
  change 3 + _ + _ + _ = 2 at a
  omega

end Bfm
