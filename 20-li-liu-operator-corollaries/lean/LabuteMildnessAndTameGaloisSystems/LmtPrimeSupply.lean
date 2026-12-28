import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.GroupTheory.OrderOfElement

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

def TameTuple {I : Type} (p : ℕ) (q : I → ℕ) : Prop :=
  Function.Injective q ∧ ∀ i, (q i).Prime ∧ p < q i ∧ q i ≡ 1 [MOD p]

theorem distinct_primes (I : Type) [Fintype I] (p D : ℕ) (hp : 0 < p) (hd : 0 < D) :
    ∃ q : I → ℕ, TameTuple p q ∧ ∀ i, q i ≡ 1 [MOD D] := by
  let S := {n : ℕ | n.Prime ∧ n ≡ 1 [MOD p*D]} \ Set.Iic p
  have h : S.Infinite :=
    (Nat.infinite_setOfPred_prime_modEq_one (Nat.mul_pos hp hd).ne').sdiff (Set.finite_Iic _)
  let f := Set.Infinite.natEmbedding S h
  let g : I ↪ ℕ := (Fintype.equivFin I).toEmbedding.trans Fin.valEmbedding
  refine ⟨fun i => (f (g i)).val, ⟨fun _ _ e => g.injective (f.injective (Subtype.ext e)), ?_⟩, ?_⟩
  · intro i
    have a := (f (g i)).property
    exact ⟨a.1.1,lt_of_not_ge a.2,a.1.2.of_dvd (dvd_mul_right _ _)⟩
  · exact fun i => (f (g i)).property.1.2.of_dvd (dvd_mul_left _ _)

end LabuteMildnessAndTameGaloisSystems

end
