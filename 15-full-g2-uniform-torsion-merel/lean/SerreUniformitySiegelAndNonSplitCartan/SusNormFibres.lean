import SerreUniformitySiegelAndNonSplitCartan.SusInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

theorem fibreCard {G A : Type} [Group G] [Group A] (f : G →* A)
    (hf : Function.Surjective f) (y : A) :
    Nat.card {x : G // f x = y} = Nat.card f.ker := by
  obtain ⟨a, rfl⟩ := hf y
  exact Nat.card_congr (f.fiberEquivKer a)

theorem normOnto (p : Nat.Primes) : Function.Surjective (unitNorm p) :=
  FiniteField.unitsMap_norm_surjective _ _

theorem normKernelCard (p : Nat.Primes) : Nat.card (unitNorm p).ker = p.val + 1 := by
  have t := (unitNorm p).ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (normOnto p), Subgroup.card_top,
    Nat.card_units, Nat.card_zmod, Nat.card_units, GaloisField.card p.val 2 (by decide)] at t
  have h := p.property.two_le
  apply Nat.eq_of_mul_eq_mul_right (show 0 < p.val - 1 by omega)
  rw [t]
  have hs : 1 ≤ p.val ^ 2 := by nlinarith
  nlinarith [Nat.sub_add_cancel hs, Nat.sub_add_cancel (show 1 ≤ p.val by omega)]

theorem antiCard (p : Nat.Primes) : Nat.card (Anti p) = p.val + 1 :=
  (fibreCard (unitNorm p) (normOnto p) (-1)).trans (normKernelCard p)

theorem normKernelCyclic (p : Nat.Primes) : IsCyclic (unitNorm p).ker := inferInstance

theorem scalarSquare {p : Nat.Primes} (a : Anti p) (ha : IsScalar a) :
    a.val.val ^ 2 = -1 := by
  obtain ⟨c, hc⟩ := ha
  have e : Algebra.norm (ZMod p.val) a.val.val = -1 :=
    congrArg Units.val a.property
  rw [← hc, Algebra.norm_algebraMap, GaloisField.finrank p.val (by decide : 2 ≠ 0)] at e
  rw [← hc, ← map_pow, e, map_neg, map_one]

end SerreUniformitySiegelAndNonSplitCartan
