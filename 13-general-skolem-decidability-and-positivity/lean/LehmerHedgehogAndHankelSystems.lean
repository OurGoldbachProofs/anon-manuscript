module
public import LehmerHedgehogAndHankelSystems.LhhExcessHouse
public import LehmerHedgehogAndHankelSystems.LhhFamily
public import LehmerHedgehogAndHankelSystems.LhhGain
public import LehmerHedgehogAndHankelSystems.LhhHankelSharp
public import LehmerHedgehogAndHankelSystems.LhhHouse
public import LehmerHedgehogAndHankelSystems.LhhSalem
public import LehmerHedgehogAndHankelSystems.LhhSalemTen
public import LehmerHedgehogAndHankelSystems.LhhVanishing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace LehmerHedgehogAndHankelSystems

open Polynomial

/-- Rationality over the ground domain is detected after any injective
base change to a domain, even without a prescribed denominator. -/
theorem rational_base_change {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (φ : R →+* S) (hφ : Function.Injective φ) (f : PowerSeries R) :
    IsRational (PowerSeries.map φ f) ↔ IsRational f := by
  simp only [kronecker_iff, ← map_hankel_det, show ∀ a, φ a = 0 ↔ a = 0 from
    fun _ => hφ.eq_iff' (map_zero φ)]

theorem dimitrov_budget {P : ℤ[X]} (h0 : P.coeff 0 = 1) (hi : Irreducible P)
    (hw : HasWanderingRoot P) {f : PowerSeries ℤ} (hf : IsDimitrovSeries P f) :
    NetGain (PowerSeries.map (Int.castRingHom ℚ) f) ↔ P.comp (-X) = P := by
  rw [net_gain_iff, rational_base_change _ Int.cast_injective, parity_classification h0 hi hw hf]

/-- The same reciprocal irreducibles exhibit a uniform measure gap, an
integral cubic Frobenius root and unbounded nonzero Dimitrov minors. -/
theorem family_certificate (k : ℕ) {b : ℤ} (hb : b ≠ 0) :
    let P := liftFamily (3^k) b
    P.Monic ∧ P.natDegree = 6*3^k ∧ P.reverse = P ∧
      Irreducible (P.map (algebraMap ℤ ℚ)) ∧ P.coeff 1 = 18*b ∧
      16/5 < measure P ∧
      (∃ F : PowerSeries ℤ, PowerSeries.constantCoeff F = 1 ∧
        F^3 * PowerSeries.expand 3 (by decide) (P : PowerSeries ℤ) = (P : PowerSeries ℤ)^3) ∧
      (∃ u : PowerSeries ℤ, PowerSeries.constantCoeff u = 1 ∧ u^3 = (P : PowerSeries ℤ) ∧
        ∀ r : ℕ, ∃ N ≥ r, 1 ≤ |(hankel N u).det|) ∧
      ∃ f : PowerSeries ℤ, IsDimitrovSeries P f ∧
        ∀ r : ℕ, ∃ N ≥ r, 1 ≤ |(hankel N f).det| := by
  have ht : 0 < 3^k := by positivity
  obtain ⟨hm,hd⟩ := liftFamily_data ht b
  have h0 : (liftFamily (3^k) b).coeff 0 = 1 := by
    rw [← liftFamily_symmetry ht b, coeff_zero_reverse]
    exact hm.leadingCoeff
  exact ⟨hm,hd,liftFamily_symmetry ht b,
    (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp (liftFamily_irreducible k b),
    liftFamily_linear _ ht b,liftFamily_gap k b,liftFamily_integral_root k b,
    excess_minors (by decide : Nat.Prime 3) h0 (liftFamily_irreducible k b)
      (liftFamily_excess _ b),liftFamily_minors k hb⟩

#print axioms rational_base_change
#print axioms dimitrov_budget
#print axioms family_certificate

end LehmerHedgehogAndHankelSystems

