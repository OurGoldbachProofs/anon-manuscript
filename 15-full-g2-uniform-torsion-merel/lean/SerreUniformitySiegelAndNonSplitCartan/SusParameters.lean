import SerreUniformitySiegelAndNonSplitCartan.SusNormFibres

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

theorem antiInjective (p : Nat.Primes) :
    Function.Injective (fun a : Anti p => a.val.val) :=
  fun _ _ he => Subtype.ext (Units.ext he)

theorem parameterInjective (p : Nat.Primes) : Function.Injective (@parameter p) :=
  fun _ _ he => Subtype.ext (antiInjective p he)

theorem scalarCard (p : Nat.Primes) :
    Nat.card {a : Anti p // IsScalar a} ≤ 2 := by
  classical
  let T := {a : Anti p // IsScalar a}
  let f : T → GaloisField p.val 2 := fun a => a.val.val.val
  by_cases h : Nonempty T
  · obtain ⟨a⟩ := h
    let s : Finset (GaloisField p.val 2) := {f a, -f a}
    have hm (b : T) : f b ∈ s := by
      have e : f b ^ 2 = f a ^ 2 :=
        (scalarSquare _ b.property).trans (scalarSquare _ a.property).symm
      simpa [s] using (sq_eq_sq_iff_eq_or_eq_neg.mp e)
    have hi : Function.Injective (fun b : T => (⟨f b, hm b⟩ : s)) :=
      fun _ _ e => Subtype.ext (antiInjective p (congrArg Subtype.val e))
    exact (Nat.card_le_card_of_injective _ hi).trans (by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact Finset.card_le_two)
  · let : IsEmpty T := not_nonempty_iff.mp h
    change Nat.card T ≤ _
    simp

theorem parameterLower (p : Nat.Primes) : p.val + 1 ≤ Nat.card (Genuine p) + 2 := by
  classical
  let : Fintype (Anti p) := Fintype.ofFinite _
  have ha := antiCard p
  have hs := scalarCard p
  unfold Genuine
  rw [Nat.card_eq_fintype_card] at ha hs ⊢
  rw [Fintype.card_subtype_compl]
  omega

end SerreUniformitySiegelAndNonSplitCartan
