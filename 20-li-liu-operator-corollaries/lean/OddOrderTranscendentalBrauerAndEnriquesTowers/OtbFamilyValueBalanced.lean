import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbFamilyValueIdentity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cubic


open Eisen

variable {D p : ℕ} {M x y z t u v : ℤ}

theorem primitive_contradiction [hp : Fact p.Prime] (hn : Primitive x y z t)
    (hD : ¬IsCubeAt D p) (hM : (M:ZMod p) ≠ 0) (hu : (u:ZMod p) ≠ 0)
    (he : x^3+M^2*y^3+(D:ℤ)*z^3+u*t^3=0)
    (hy : (M:ZMod p)^2*y^3 = 0) (ht : (u:ZMod p)*t^3 = 0) : False := by
  have hy' : (y:ZMod p) = 0 := by simpa [hM] using hy
  have ht' : (t:ZMod p) = 0 := by simpa [hu] using ht
  have he' := congrArg (Int.castRingHom (ZMod p)) he
  simp [hy',ht'] at he'
  obtain ⟨hx,hz⟩ := cubic_zero (A := (D:ZMod p)) (R := (x:ZMod p)) (S := (z:ZMod p)) hD he'
  exact hn p hp.out ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy',
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ht'⟩

theorem partner_unit [hp : Fact p.Prime] (ρ : E →+* ZMod p) (h3 : p ≠ 3)
    (hn : Primitive x y z t) (hD : ¬IsCubeAt D p) (hM : (M:ZMod p) ≠ 0)
    (hu : (u:ZMod p) ≠ 0) (he : x^3+M^2*y^3+(D:ℤ)*z^3+u*t^3=0)
    (hv : v^3=M^2*u*(D:ℤ))
    (ha : ¬∃ c : ZMod p, c^3=ρ ((M:E)^2*u))
    (hf : ρ (value M u v y z t) = 0) : ρ (partner M u v y z t) ≠ 0 := by
  have h := congrArg ρ (factorization he hv)
  rw [map_mul, hf, zero_mul, map_add, map_mul, map_pow, map_pow] at h
  have hr := (cubic_zero ha h.symm).1
  intro hh
  simp only [value, residual, partner, cofactor, conjugateTerm,
    map_sub, map_mul, map_add, map_pow, map_intCast] at hf hh hr
  have h3' : (3:ZMod p) ≠ 0 := by
    intro h'
    rw [← Nat.cast_ofNat (R := ZMod p), ZMod.natCast_eq_zero_iff] at h'
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h')
  obtain ⟨hy,ht⟩ := common_zero (root_prim h3 ρ) h3' hf hh hr
  exact primitive_contradiction hn hD hM hu he hy ht

theorem value_balanced (hn : Primitive x y z t) (hM : M ∣ (D:ℤ))
    (hu : ∀ q : ℕ, q.Prime → (q:ℤ) ∣ u → q=2)
    (he : x^3+M^2*y^3+(D:ℤ)*z^3+u*t^3=0) (hv : v^3=M^2*u*(D:ℤ)) :
    Balanced D (value M u v y z t) := by
  intro p hp hs π hπ hD
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ρ,hρ⟩ := Eisen.residue hπ
  by_cases hf : ρ (value M u v y z t) = 0
  · have hM' : (M:ZMod p) ≠ 0 := by
      intro hm
      have h := dvd_trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm) hM
      apply hD
      exact ⟨0, by simpa using ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h).symm⟩
    have hu' : (u:ZMod p) ≠ 0 := by
      intro h
      have h2 := hu p hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
      omega
    have ha : ¬∃ c : ZMod p, c^3=ρ ((M:E)^2*u) := by
      rw [map_mul,map_pow,map_intCast,map_intCast]
      apply no_cube_partner (v := (v:ZMod p)) (d := (D:ZMod p))
        (mul_ne_zero (pow_ne_zero _ hM') hu') _ hD
      simpa using congrArg (Int.castRingHom (ZMod p)) hv
    exact cubic_multiplicity hπ ρ hρ ha
      (partner_unit ρ (by omega) hn hD hM' hu' he hv ha hf) (factorization he hv)
  rw [multiplicity_eq_zero_of_not_dvd (mt (hρ _).mpr hf)]
  exact dvd_zero _

end Cubic
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
