import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbEisenCharacterJacobi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Eisen

/-! Frobenius on cubic Gauss sums. The auxiliary field contains the values of a
primitive additive character. Only the final identities descend to the residue field. -/

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] {θ : MulChar (ZMod p) K}
  {ψ : AddChar (ZMod p) K}

lemma gaussCube (h : θ ≠ 1) (h3 : θ ^ 3 = 1) (hψ : ψ.IsPrimitive) :
    gaussSum θ ψ ^ 3 = p * jacobiSum θ θ := by
  have ho := orderOf_eq_prime h3 h
  have hg := gaussSum_pow_eq_prod_jacobiSum (χ := θ) (by rw [ho]; decide) hψ
  have hi : Finset.Ico 1 (3 - 1 : ℕ) = {1} := by decide
  rw [ho, MulChar.val_neg_one_eq_one_of_odd_order (by decide) h3, ZMod.card, hi,
    Finset.prod_singleton, pow_one, one_mul] at hg
  exact hg

lemma frobShift (θ : MulChar (ZMod p) K) (ψ : AddChar (ZMod p) K)
    (q : ℕ) [Fact q.Prime] [CharP K q] (hne : q ≠ p) :
    gaussSum θ ψ ^ q = ((θ ^ q)⁻¹) (q : ZMod p) * gaussSum (θ ^ q) ψ := by
  have hn : (q : ZMod p) ≠ 0 :=
    CharP.cast_ne_zero_of_ne_of_prime _ (Fact.out (p := q.Prime)) hne.symm
  rw [gaussSum_frob, AddChar.pow_mulShift]
  exact gaussSum_mulShift_eq (θ ^ q) ψ (Units.mk0 _ hn)

lemma gaussAtSplit (h : θ ≠ 1) (h3 : θ ^ 3 = 1) (hψ : ψ.IsPrimitive)
    (q : ℕ) [Fact q.Prime] [CharP K q] (hne : q ≠ p) (hq : q % 3 = 1) :
    (p * jacobiSum θ θ) ^ ((q - 1) / 3) = θ (q : ZMod p) ^ 2 := by
  have hc : (Fintype.card (ZMod p) : K) ≠ 0 := by
    rw [ZMod.card]
    exact CharP.cast_ne_zero_of_ne_of_prime _ (Fact.out (p := p.Prime)) hne
  have ht : θ ^ q = θ := by
    rw [← pow_mod_orderOf, orderOf_eq_prime h3 h, hq, pow_one]
  apply mul_right_cancel₀ (gaussSum_ne_zero_of_nontrivial hc h hψ)
  rw [← gaussCube h h3 hψ, ← pow_mul, ← pow_succ, show 3 * ((q - 1) / 3) + 1 = q by omega,
    frobShift θ ψ q hne, ht, cubicInv h3, MulChar.pow_apply' θ two_ne_zero]

lemma gaussAtTwo [CharP K 2] (h : θ ≠ 1) (h3 : θ ^ 3 = 1) (hψ : ψ.IsPrimitive)
    (hp : p ≠ 2) : jacobiSum θ θ = θ 2 := by
  have hc : (p : K) ≠ 0 :=
    CharP.cast_ne_zero_of_ne_of_prime _ (Fact.out (p := p.Prime)) hp.symm
  have hm := gaussSum_mul_gaussSum_pow_orderOf_sub_one h hψ
  rw [orderOf_eq_prime h3 h, MulChar.val_neg_one_eq_one_of_odd_order (by decide) h3,
    ZMod.card, one_mul] at hm
  change gaussSum θ ψ * gaussSum (θ ^ 2) ψ = p at hm
  have hinv : (θ ^ 2)⁻¹ = θ := by rw [← cubicInv h3, inv_inv]
  apply mul_left_cancel₀ hc
  rw [← gaussCube h h3 hψ, pow_succ', frobShift θ ψ 2 hp.symm, hinv, Nat.cast_ofNat,
    mul_left_comm, hm, mul_comm]

end Eisen
end OddOrderTranscendentalBrauerAndEnriquesTowers
