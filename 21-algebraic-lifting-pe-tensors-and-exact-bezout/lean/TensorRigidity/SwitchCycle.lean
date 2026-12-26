import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.DeriveFintype

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.Switch

variable {I J V K : Type}

/-- The normalized column at an occurrence chooses its own row or the next row. -/
def selectRow (s : Equiv.Perm I) (c : I → Bool) (i : I) : I :=
  if c i then s i else i

theorem select_injective [Finite I] (s : Equiv.Perm I) (c : I → Bool) :
    Function.Injective (selectRow s c) ↔ ∀ i, c (s i) = c i := by
  constructor
  · intro h i
    have hs := Finite.injective_iff_surjective.mp h
    cases hc : c i <;> cases hd : c (s i)
    · rfl
    · obtain ⟨a, ha⟩ := hs (s i)
      cases he : c a
      · have eq : a = s i := by simpa [selectRow, he] using ha
        rw [eq, hd] at he
        contradiction
      · have eq : s a = s i := by simpa [selectRow, he] using ha
        rw [s.injective eq, hc] at he
        contradiction
    · have eq : i = s i := h (by simp [selectRow, hc, hd])
      rw [← eq, hc] at hd
      contradiction
    · rfl
  · intro hc i k h
    have ht (a) : c (selectRow s c a) = c a := by
      unfold selectRow
      split
      · exact hc a
      · rfl
    have he := (ht i).symm.trans ((congrArg c h).trans (ht k))
    unfold selectRow at h
    rw [he] at h
    split at h
    · exact s.injective h
    · exact h

/-- An assignment is evaluated on a list of occurrences, with arbitrary clause sizes. -/
def Satisfies (owner : I → V) (clause : I → J) (positive : I → Bool) (b : V → Bool) : Prop :=
  ∀ j, ∃ i, clause i = j ∧ b (owner i) = positive i

/-- The fibres of the map to variables are exactly the cycles of the permutation. -/
def Cycles (s : Equiv.Perm I) (owner : I → V) : Prop :=
  ∀ i k, owner i = owner k ↔ ∃ n : ℕ, (s : I → I)^[n] i = k

theorem cycles_constant (s : Equiv.Perm I) (owner : I → V) (c : I → Bool)
    (hs : Cycles s owner) (hc : ∀ i, c (s i) = c i) :
    ∃ b : V → Bool, ∀ i, b (owner i) = c i := by
  classical
  refine ⟨fun v => decide (∃ k, owner k = v ∧ c k = true), fun i => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, ht⟩
    obtain ⟨n, hn⟩ := (hs k i).mp hk
    rw [← hn]
    clear hn
    induction n with
    | zero => exact ht
    | succ n ih => rw [Function.iterate_succ_apply', hc, ih]
  · exact fun h => ⟨i, rfl, h⟩

variable [Field K]

/-- The forbidden slopes never include the two truth values. -/
def Allowed (x y : K) : Prop :=
  y ≠ 0 ∧ ∀ a : K, a ≠ 0 → a ≠ 1 → x - a * y ≠ 0

theorem allowed_iff (x y : K) : Allowed x y ↔ y ≠ 0 ∧ (x = 0 ∨ x = y) := by
  constructor
  · rintro ⟨hy, ha⟩
    refine ⟨hy, ?_⟩
    by_cases hx : x = 0
    · exact Or.inl hx
    right
    by_contra hn
    have h : x / y ≠ 1 := by
      intro he
      exact hn (by simpa [he] using (div_mul_cancel₀ x hy).symm)
    apply ha (x / y) (div_ne_zero hx hy) h
    rw [div_mul_cancel₀ x hy, sub_self]
  · rintro ⟨hy, hx⟩
    refine ⟨hy, fun a h0 h1 h => ?_⟩
    have he := sub_eq_zero.mp h
    rcases hx with rfl | rfl
    · exact mul_ne_zero h0 hy he.symm
    · exact h1 (mul_right_cancel₀ hy (he.symm.trans (one_mul _).symm))

/-- Decode a Boolean value of the underlying variable, reversing a negative literal. -/
def decode [DecidableEq K] (positive : I → Bool) (x : I → K) (i : I) : Bool :=
  if x i = 0 then !(positive i) else positive i

theorem decode_eq [DecidableEq K] (positive : I → Bool) (x : I → K) (i : I) :
    decode positive x i = positive i ↔ x i ≠ 0 := by
  by_cases h : x i = 0 <;> cases hp : positive i <;> simp [decode, h, hp]

end TensorRigidity.Switch
