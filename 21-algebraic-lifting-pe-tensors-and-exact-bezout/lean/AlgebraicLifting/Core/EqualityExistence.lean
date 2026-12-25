import AlgebraicLifting.Core.EqualityBound

/-! Realization of the equality family for a prescribed numerical prime power. -/

noncomputable section
namespace AlgebraicLifting.Core.Equality
open scoped Classical

/-- The fields, power labels, representatives and equations all occur in the
conclusion. In particular the assertion does not require a supplied tower. -/
theorem every_prime_power {q e r h : ℕ} (hq : IsPrimePow q) (he : 2 ≤ e) (hr : 0 < r)
    (hh : h ∣ (q ^ (e * r) - 1) / (q ^ e - 1)) (m : ℕ) :
    ∃ (F K : Type) (_ : Field F) (_ : Field K) (_ : Fintype F) (_ : Fintype K)
      (_ : Algebra F K) (v : Fin m → K) (D : (Fin m → Tag K h) → Fin m → Kˣ),
      Fintype.card F = q ∧ Fintype.card K = q ^ (e * r) ∧
      (∀ a, labels h (D a) = a) ∧ Fintype.card (Fin m → Tag K h) = h ^ m ∧
      (∀ a, Fintype.card {x : zeros F 1 v D // rootLabel F 1 v D x = a} = q ^ m) ∧
      Fintype.card (zeros F 1 v D) = (h * q) ^ m ∧
      TranslateBounds (fun x : zeros F 1 v D => x.val) (pullPower (dilation h)) ((h * q) ^ m) := by
  obtain ⟨p, n, hp, rfl⟩ := (isPrimePow_iff_pow_succ q).mp hq
  let : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let : NeZero e := ⟨by omega⟩
  let : NeZero r := ⟨hr.ne'⟩
  let F := GaloisField p (n+1)
  let : Fintype F := Fintype.ofFinite _
  let L := FiniteField.Extension F p e
  let : Fintype L := Fintype.ofFinite _
  let : CharP L p := CharP.of_ringHom_of_ne_zero (algebraMap F L) p (Nat.prime_iff.mpr hp).ne_zero
  let K := FiniteField.Extension L p r
  let : Fintype K := Fintype.ofFinite _
  let : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  let : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq' rfl
  have hF : Fintype.card F = p ^ (n+1) := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card p _ (by omega)
  have hL : Fintype.card L = Fintype.card F ^ e := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    exact FiniteField.natCard_extension F p e
  have hK : Fintype.card K = Fintype.card F ^ (e * r) := by
    rw [pow_mul, ← hL, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    exact FiniteField.natCard_extension L p r
  rw [← hF] at hh ⊢
  obtain ⟨v,D,hD,ht,ha,hz⟩ := prime_power_family F L K (Fin m) he hL hK hh
  rw [← hK, ← hL] at hh
  have hb := bound F (tower_dvd L K hh).1 1 v D
  simp only [Fintype.card_fin] at ht ha hz hb
  exact ⟨F, K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    v, D, rfl, hK, hD, ht, ha, hz, hb⟩

end AlgebraicLifting.Core.Equality
