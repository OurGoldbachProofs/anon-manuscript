import AlonTarsiAndRotaBasisSystems.AtrNormalize
import AlonTarsiAndRotaBasisSystems.AtrCount2Part00
import AlonTarsiAndRotaBasisSystems.AtrCount4Part00
import AlonTarsiAndRotaBasisSystems.AtrCount6Part01
import AlonTarsiAndRotaBasisSystems.AtrCount8Part19

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr

variable {n p : ℕ}

theorem coefficient_iff {R : Type*} [CommRing R] [Nontrivial R] :
    (imbalance (Fin n) : R) ≠ 0 ↔ (Glynn.coefficient n : R) ≠ 0 := by
  rw [janssen, symbol_eq, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  constructor
  · exact fun h hz => h (by rw [hz, mul_zero])
  intro h hz
  apply h
  have hu : IsUnit ((-1 : R) ^ (Fintype.card (Fin n) * (Fintype.card (Fin n) - 1) / 2)) :=
    IsUnit.pow _ isUnit_one.neg
  exact hu.mul_left_cancel (hz.trans (mul_zero _).symm)

theorem glynn (hp : Nat.Prime p) (h : n+1 = p) : imbalance (Fin n) ≠ 0 := by
  rw [janssen, symbol_eq]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (Glynn.prime_nonzero hp h)

theorem drisko (hp : Nat.Prime p) (ho : Odd p) : imbalance (Fin (p+1)) ≠ 0 := by
  rw [janssen, symbol_eq]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (Drisko.prime_nonzero hp ho)

section Consequences

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem rota_mod [CharP K p] (h : ¬ (p : ℤ) ∣ Glynn.coefficient n)
    (B : Fin n → Module.Basis (Fin n) K V) : Rota B :=
  huang_rota (coefficient_iff.mpr (mt (CharP.intCast_eq_zero_iff K p _).mp h)) B

theorem rota_glynn [CharZero K] (hp : p.Prime) (h : n + 1 = p)
    (B : Fin n → Module.Basis (Fin n) K V) : Rota B :=
  huang_rota_zero (glynn hp h) B

theorem rota_glynn_mod [CharP K p] (hp : p.Prime) (h : n + 1 = p)
    (B : Fin n → Module.Basis (Fin n) K V) : Rota B := by
  let : Fact p.Prime := ⟨hp⟩
  apply rota_mod (p := p) _ B
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Glynn.prime_residue h]
  exact one_ne_zero

theorem rota_drisko [CharZero K] (hp : p.Prime) (ho : Odd p)
    (B : Fin (p+1) → Module.Basis (Fin (p+1)) K V) : Rota B :=
  huang_rota_zero (drisko hp ho) B

end Consequences

theorem order2 : imbalance (Fin 2) = 2 ∧ normalized 2 = 1 := by
  rw [normalized, janssen, Exchange.Order2.coefficient, Fintype.card_fin]
  decide

theorem order4 : imbalance (Fin 4) = 576 ∧ normalized 4 = 4 := by
  rw [normalized, janssen, Exchange.Order4.coefficient, Fintype.card_fin]
  decide

theorem order6 : imbalance (Fin 6) = 199065600 ∧ normalized 6 = 2304 := by
  rw [normalized, janssen, Exchange.Order6.coefficient, Fintype.card_fin]
  decide

theorem order8 : imbalance (Fin 8) = 1262123552342016000 ∧ normalized 8 = 6210846720 := by
  rw [normalized, janssen, Exchange.Order8.coefficient, Fintype.card_fin]
  decide

/-- The first three removed factors at 2p+2 need not exhaust the valuation for p = 3. -/
theorem calibration8 :
    normalized 8 / 3^3 % 3 = 0 ∧ normalized 8 / 3^6 % 3 ≠ 0 ∧
      normalized 8 = (2:ℤ)^17 * 3^6 * 5 * 13 := by
  rw [order8.2]
  decide

theorem jet8 : Jet.residue 3 6 1 = 80 * 6210846720 := by
  have hn := normalized_eq (m := 6) (by exact ⟨3, rfl⟩)
  rw [order8.2] at hn
  have he : (-1 : ℤ) ^ ((6+2)*(6+1)/2 : ℕ) = 1 := by decide
  rw [he, one_mul] at hn
  rw [Jet.corrected (m := 6) (u := 80) (by decide : Nat.Prime 3) (by decide), ← hn]

end Atr
