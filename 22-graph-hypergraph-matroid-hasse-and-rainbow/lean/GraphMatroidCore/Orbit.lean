import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.Finite

namespace GraphMatroid
open AddAction

variable {A X : Type*} [Finite A] [Finite X]

theorem countOrbits (A X : Type*) [AddGroup A] [Finite A] [Finite X] [AddAction A X]
    (d : ℕ) (h : ∀ x : X, d ∣ Nat.card (orbit A x)) : d ∣ Nat.card X := by
  classical
  let _ := Fintype.ofFinite (orbitRel.Quotient A X)
  rw [Nat.card_congr (selfEquivSigmaOrbits A X), Nat.card_sigma]
  exact Finset.dvd_sum fun _ _ => h _

theorem freeDivides (A X : Type*) [AddGroup A] [Finite A] [Finite X] [AddAction A X]
    (h : ∀ (x : X) (a : A), a +ᵥ x = x → a = 0) : Nat.card A ∣ Nat.card X := by
  apply countOrbits A X
  intro x
  have hs : stabilizer A x = ⊥ := eq_bot_iff.mpr fun a ha => h x a ha
  have hc := (stabilizer A x).card_eq_card_quotient_mul_card_addSubgroup
  rw [AddSubgroup.card_eq_one.mpr hs, mul_one] at hc
  rw [Nat.card_congr (orbitEquivQuotientStabilizer A x), ← hc]

theorem splitCount (X : Type*) [Finite X] (P : X → Prop) :
    Nat.card X = Nat.card {x // P x} + Nat.card {x // ¬ P x} := by
  classical
  rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl P)]

theorem punctured (X : Type*) [Finite X] [Zero X] :
    Nat.card {x : X // x ≠ 0} = Nat.card X - 1 := by
  have h := splitCount X (· = 0)
  have u : Nat.card {x : X // x = 0} = 1 := by simp
  rw [u] at h
  exact Nat.eq_sub_of_add_eq (by rw [h, add_comm])

theorem outsideFixed [AddCommGroup X] [AddAction X A] (H : AddSubgroup X)
    (hmin : ∀ K : AddSubgroup X, K ≠ ⊥ → H ≤ K) :
    Nat.card X ∣ Nat.card {a : A // ¬ H ≤ stabilizer X a} := by
  let Y := {a : A // ¬ H ≤ stabilizer X a}
  let act (x : X) (a : Y) : Y :=
    ⟨x +ᵥ a.1, fun bad => a.2 (fun t ht => by
      have e : t +ᵥ (x +ᵥ a.1) = x +ᵥ a.1 := bad ht
      rw [← add_vadd, add_comm, add_vadd] at e
      exact (AddAction.injective x) e)⟩
  let _ : AddAction X Y := {
    vadd := act
    zero_vadd := fun a => Subtype.ext (zero_vadd X a.val)
    add_vadd := fun x y a => Subtype.ext (add_vadd x y a.val) }
  apply freeDivides X Y
  intro a x hx
  have hk : stabilizer X a.val = ⊥ := by
    by_contra hc
    exact a.property (hmin _ hc)
  have hm : x ∈ stabilizer X a.val := congrArg Subtype.val hx
  rwa [hk, AddSubgroup.mem_bot] at hm

end GraphMatroid
