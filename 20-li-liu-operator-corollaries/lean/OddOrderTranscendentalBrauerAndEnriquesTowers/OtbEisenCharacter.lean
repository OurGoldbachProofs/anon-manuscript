import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbEisenCharacterGauss

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Eisen

/-! Cubic reciprocity for Jacobi sums under reduction of the Eisenstein integers. -/

variable {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) E}

/-- The split-prime formula only needs the residue class modulo three. -/
theorem reciprocitySplit (h : χ ≠ 1) (h3 : χ ^ 3 = 1) {q : ℕ} [Fact q.Prime]
    (hne : q ≠ p) (hq : q % 3 = 1) {K : Type*} [Field K] [CharP K q]
    (f : E →+* K) (hf : f w ≠ 1) :
    f (p * jacobiSum χ χ) ^ ((q - 1) / 3) = f ((χ q) ^ 2) := by
  have hn : ringChar K ≠ ringChar (ZMod p) := by
    rw [ringChar.eq K q, ringChar.eq (ZMod p) p]
    exact hne
  let ψ := AddChar.FiniteField.primitiveChar (ZMod p) K hn
  let L := CyclotomicField ψ.n K
  have : CharP L q := (Algebra.charP_iff K L q).mp inferInstance
  let j := algebraMap K L
  let g := j.comp f
  have hg : g w ≠ 1 := (map_ne_one_iff j j.injective).mpr hf
  have H := gaussAtSplit (cubicNonzero h h3 g hg) (cubicMap h3 g) ψ.prim q hne hq
  apply j.injective
  rw [map_pow]
  change g _ ^ _ = g _
  rw [map_mul, map_natCast, ← jacobiSum_ringHomComp, map_pow]
  exact H

theorem reciprocity (h : χ ≠ 1) (h3 : χ ^ 3 = 1) {q : ℕ} [Fact q.Prime]
    (hne : q ≠ p) (hq : q % 9 = 4) (f : E →+* ZMod q) (hf : f w ≠ 1) :
    f (p * jacobiSum χ χ) ^ ((q - 1) / 3) = f ((χ q) ^ 2) :=
  reciprocitySplit h h3 hne (by omega) f hf

/-- At two the Frobenius takes a character to its inverse. -/
theorem atTwo (h : χ ≠ 1) (h3 : χ ^ 3 = 1) (hp : p ≠ 2) {K : Type*} [Field K] [CharP K 2]
    (g : E →+* K) (hg : g w ≠ 1) :
    g (jacobiSum χ χ) = g (χ 2) := by
  have hn : ringChar K ≠ ringChar (ZMod p) := by
    rw [ringChar.eq K 2, ringChar.eq (ZMod p) p]
    exact hp.symm
  let ψ := AddChar.FiniteField.primitiveChar (ZMod p) K hn
  let L := CyclotomicField ψ.n K
  have : CharP L 2 := (Algebra.charP_iff K L 2).mp inferInstance
  let j := algebraMap K L
  let f := j.comp g
  have hf : f w ≠ 1 := (map_ne_one_iff j j.injective).mpr hg
  have H := gaussAtTwo (cubicNonzero h h3 f hf) (cubicMap h3 f) ψ.prim hp
  apply j.injective
  change f _ = f _
  rw [← jacobiSum_ringHomComp]
  exact H

end Eisen
end OddOrderTranscendentalBrauerAndEnriquesTowers
