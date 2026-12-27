module
public import LehmerHedgehogAndHankelSystems.LhhGraeffe

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace LehmerHedgehogAndHankelSystems

open Polynomial
open PowerSeries in
lemma catalan_radical (T : PowerSeries ℤ) (h : constantCoeff T = 0) :
    ∃ S : PowerSeries ℤ, constantCoeff S = 1 ∧ S^2 = 1 + 4*T := by
  have hT : HasSubst (-T) := HasSubst.of_constantCoeff_zero (by
    change constantCoeff (-T) = 0
    rw [map_neg, h, neg_zero])
  let φ : PowerSeries ℕ →+* PowerSeries ℤ :=
    (substAlgHom (R := ℤ) hT).toRingHom.comp (PowerSeries.map (Nat.castRingHom ℤ))
  have hx : φ PowerSeries.X = -T := by
    change (substAlgHom (R := ℤ) hT) (PowerSeries.map _ PowerSeries.X) = _
    rw [PowerSeries.map_X, substAlgHom_X]
  have e := congrArg φ catalanSeries_sq_mul_X_add_one
  rw [map_add, map_mul, map_pow, hx, map_one] at e
  refine ⟨1 + 2*T*φ catalanSeries, by simp [h], ?_⟩
  linear_combination -4*T*e

lemma radical_pair {A B : PowerSeries ℤ} (ha : PowerSeries.constantCoeff A = 1)
    (hb : PowerSeries.constantCoeff B = 1) (h : ∃ V, B = A + 4*V) :
    ∃ S : PowerSeries ℤ, PowerSeries.constantCoeff S = 1 ∧ S^2 = A*B := by
  obtain ⟨V, rfl⟩ := h
  rw [map_add, map_mul, map_ofNat, ha] at hb
  have hv : PowerSeries.constantCoeff V = 0 := by omega
  have hu : IsUnit A := PowerSeries.isUnit_iff_constantCoeff.mpr (ha ▸ isUnit_one)
  obtain ⟨U, hu⟩ := hu.exists_right_inv
  obtain ⟨S, hs, e⟩ := catalan_radical (U*V) (by rw [map_mul, hv, mul_zero])
  refine ⟨A*S, by rw [map_mul, ha, hs, one_mul], ?_⟩
  rw [mul_pow, e]
  linear_combination 4*A*V*hu

def radicand (P : ℤ[X]) : ℤ[X] := graeffe P * graeffe (graeffe P)

def IsDimitrovSeries (P : ℤ[X]) (f : PowerSeries ℤ) : Prop :=
  PowerSeries.constantCoeff f = 1 ∧ f^2 = (radicand P : PowerSeries ℤ)

theorem dimitrov_series {P : ℤ[X]} (h : P.coeff 0 = 1) :
    ∃! f, IsDimitrovSeries P f := by
  have a : (graeffe P).coeff 0 = 1 := by simp [graeffe_constant, h]
  have b : (graeffe (graeffe P)).coeff 0 = 1 := by simp [graeffe_constant, h]
  obtain ⟨V, hv⟩ := arnold_smyth_four P
  obtain ⟨S,hs,he⟩ := radical_pair (A := ↑(graeffe P)) (B := ↑(graeffe (graeffe P)))
    (by rw [constantCoeff_coe, a]) (by rw [constantCoeff_coe, b])
    ⟨(V : PowerSeries ℤ), by
      rw [hv, Polynomial.coe_add, Polynomial.coe_mul]
      exact congrArg (fun c : PowerSeries ℤ => (graeffe P : PowerSeries ℤ) + c * V)
        (map_ofNat coeToPowerSeries.ringHom 4)⟩
  rw [← Polynomial.coe_mul] at he
  refine ⟨S, ⟨hs, he⟩, ?_⟩
  rintro T ⟨ht, ht'⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ht'.trans he.symm) with e | e
  · exact e
  · rw [e, map_neg, hs] at ht
    norm_num at ht

theorem monic_dimitrov_series {P : ℤ[X]} (h : P.Monic) :
    ∃! f, IsDimitrovSeries P.reverse f := by
  apply dimitrov_series
  simpa using h.leadingCoeff

#print axioms catalan_radical
#print axioms radical_pair
#print axioms dimitrov_series
#print axioms monic_dimitrov_series

end LehmerHedgehogAndHankelSystems

