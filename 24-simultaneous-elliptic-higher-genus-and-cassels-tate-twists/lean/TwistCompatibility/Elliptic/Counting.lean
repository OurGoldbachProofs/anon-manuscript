import TwistCompatibility.Elliptic.Quadrics
import TwistCompatibility.Elliptic.Strata
import TwistCompatibility.Elliptic.Character.Fourier

noncomputable section
namespace TwistCompatibility.Elliptic
open Module Phase.System
open TwistCompatibility.Upstream.Graph
open TwistCompatibility.Upstream.Frequency (countByFibers)
open scoped Classical

variable {K : Type} [Field K] [CharP K 2] [Fintype K] {k n : ℕ}

theorem fixed_output {ι ο : Type} [Fintype ι] [Fintype ο] (D : Phase.System ι ο K)
    (hn : Fintype.card ι ≤ k) (ho : Fintype.card ο ≤ 2) :
    Nat.card {z // D.good z} * Fintype.card K ^ Fintype.card ο ≤
      uniformCost k * Fintype.card K ^ Fintype.card ι := by
  have h := D.fourier.trans (D.sum_bound hn ho)
  apply le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α := K))
    (Fintype.card ι + Fintype.card ο))
  rw [mul_assoc, ← pow_add, mul_assoc, ← pow_add,
    show Fintype.card ο + (Fintype.card ι + Fintype.card ο) =
      Fintype.card ι + 2 * Fintype.card ο by omega,
    show Fintype.card ι + (Fintype.card ι + Fintype.card ο) =
      2 * Fintype.card ι + Fintype.card ο by omega]
  exact h

namespace Ports
variable {P : Ports K n} {D : Data K k} {f : Fin k → K} {S : Finset (Fin k)}

abbrev solutions (P : Ports K n) (D : Data K k) (f : Fin k → K) (S : Finset (Fin k)) :=
  {w : (Fin n → K) × (Fin k → V K) // P.Locus D f S w.1 w.2}

/-- The cost of the admissible outputs exactly cancels the saving in the fixed fiber. -/
theorem total_upper (h : Normal D) (he : ∀ i, D.e i = 0 ∨ D.e i = 1)
    (B : P.Frame D f S) :
    Nat.card (P.solutions D f S) ≤ uniformCost k * Fintype.card K ^ S.card := by
  let T := P.solutions D f S
  let : Fintype B.U := Fintype.ofFinite _
  let π : T → B.U := fun z =>
    ⟨z.val.1,(B.covers _ _ z.property.1 z.property.2.1).1⟩
  let q := Fintype.card K
  have hq : 0 < q := Fintype.card_pos
  let N := uniformCost k * q^S.card
  have fiber (p : B.U) : Fintype.card {z // π z = p} ≤ N / q^B.o := by
    let A := B.system h he p.val
    have hl (z : {z // π z = p}) : P.Locus D f S p.val z.val.val.2 := by
      rw [← congrArg Subtype.val z.property]
      exact z.val.property
    let enc : {z // π z = p} → {x // A.good x} :=
      fun z => ⟨_,toSystem B h he (hl z)⟩
    have inj : Function.Injective enc := by
      intro z w e
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext (congrArg Subtype.val (z.property.trans w.property.symm))
        (pack_inj (hl z).1 (hl w).1 (congrArg Subtype.val e))
    have hc := fixed_output (k := k) A (by simpa using S.card_le_univ) (by simpa using B.small)
    rw [Fintype.card_coe, Fintype.card_fin] at hc
    apply (Nat.le_div_iff_mul_le (pow_pos hq B.o)).mpr
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective enc inj)).trans hc
  change Nat.card T ≤ N
  rw [Nat.card_eq_fintype_card]
  refine (countByFibers π _ fiber).trans ?_
  rw [Module.card_eq_pow_finrank (K := K)]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq B.dim)).trans (Nat.mul_div_le N _)

end Ports
end TwistCompatibility.Elliptic
