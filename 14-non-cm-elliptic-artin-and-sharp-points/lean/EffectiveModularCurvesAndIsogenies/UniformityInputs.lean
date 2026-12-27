module
public import EffectiveModularCurvesAndIsogenies.PolarizationCeiling
public import EffectiveModularCurvesAndIsogenies.InertiaNorms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
/-- The full quantifier over fields is essential. This elementary family has
    computable singleton exceptional sets with unbounded prime union. -/
theorem moving_field_quantifiers :
    (∀ k : ℕ, ∃ B : ℕ, ∀ p : ℕ, p.Prime → p = k → p ≤ B) ∧
      ¬∃ B : ℕ, ∀ k p : ℕ, p.Prime → p = k → p ≤ B := by
  constructor
  · exact fun k => ⟨k, fun _ _ h => h.le⟩
  · rintro ⟨B,h⟩
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (B+1)
    exact (Nat.not_le.mpr hp) (h p p pr rfl)

def CriticalZeros (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → L s = 0 → s.re = 1/2

/-- Both zero statements are recorded independently, so either route to the
    quadratic estimate can be used. -/
theorem quadratic_analytic_input {K : Type*} [Field K] [NumberField K]
    {G : Type*} [Group G] [Finite G] {r : ℕ}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin r) ℂ}
    {coeff : (G →* Matrix.GeneralLinearGroup (Fin r) ℂ) → ℕ → ℂ}
    {Z L T : ℂ → ℂ} (erh : DedekindERH K Z) (art : ArtinRH ρ coeff T)
    (factor : ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = riemannZeta s * L s) :
    CriticalZeros L ∧ CriticalZeros T :=
  ⟨quadratic_zero_transfer erh factor, art.zeros⟩

/-- The class number estimate applies to the fundamental discriminant q.
    The map retaining one bit of orientation is an independent geometric input. -/
theorem bounded_degree_isogenies {F S : Type*} {degree : F → ℕ} {rational : F → Set S}
    {U : ℕ → ℕ} (surface : SurfacePointBound degree rational U)
    {d p : ℕ} (large : 29 < p →
      ∃ (q h k : ℕ) (L : ℂ → ℂ) (M : F) (f : Fin k → rational M × Bool),
        p ≤ q ∧ h ≤ k ∧ CriticalZeros L ∧ (CriticalZeros L → ClassEstimate q h) ∧
        degree M ≤ markingDegree d ∧ Function.Injective f) : p ≤ isogenyPrimeCap U d := by
  rcases le_or_gt p 29 with h|h
  · exact h.trans (le_max_left _ _)
  obtain ⟨q,hq,k,L,M,f,hp,ho,z,est,hd,inj⟩ := large h
  exact polarization_bound surface hp ho (est z) hd f inj

/-- A split prime may be arbitrarily large without the discriminant varying. -/
theorem gaussian_split_unbounded (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ x : ZMod p, x^2 = -1 := by
  let t := (B+2).factorial
  have ht : 0 < t := Nat.factorial_pos _
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show t^2+1 ≠ 1 by have := Nat.pow_pos ht (n:=2); omega)
  refine ⟨p,hp,?_,(t : ZMod p),?_⟩
  · by_contra! h
    have d : p ∣ t := Nat.dvd_factorial hp.pos (by omega)
    have d1 : p ∣ 1 := (Nat.dvd_add_right (dvd_pow d (by decide : 2 ≠ 0))).mp hpd
    exact hp.not_dvd_one d1
  · have h : ((t^2+1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpd
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h

theorem reduced_power_test {A : Type*} [CommGroup A] (a χ : A) (e s : ℕ)
    (inertia : (a / χ^s)^e = 1) (he : e ∣ 12) :
    a^12 = χ^(12*s) := by
  rw [mul_comm 12, pow_mul, ← div_eq_one, ← div_pow]
  obtain ⟨k,hk⟩ := he
  rw [hk, pow_mul, inertia, one_pow]

theorem norm_zero_wall {K : Type*} [Field K] [NumberField K] (p : ℕ) :
    (p : ℤ) ∣ Algebra.norm ℤ ((-1 : NumberField.RingOfIntegers K)^12-1) := by
  norm_num

#print axioms moving_field_quantifiers
#print axioms quadratic_analytic_input
#print axioms bounded_degree_isogenies
#print axioms gaussian_split_unbounded
#print axioms reduced_power_test
#print axioms norm_zero_wall
end EffectiveModularCurvesAndIsogenies
