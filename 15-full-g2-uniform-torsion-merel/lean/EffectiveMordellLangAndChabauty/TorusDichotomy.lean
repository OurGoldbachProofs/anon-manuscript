module

public import EffectiveMordellLangAndChabauty.PowerProgression

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

/-- A torsion parameter can be chosen to make either nonconstant
coordinate a primitive root of any prescribed positive order. -/
theorem torsionParameter {x : ℂˣ} {n : ℕ} (hn : n ≠ 0) (hx : x^n = 1)
    {a : ℤ} (ha : a ≠ 0) (m : ℕ) (hm : m ≠ 0) :
    ∃ t : ℂˣ, orderOf (x*t^a) = m ∧ ∃ k : ℕ, k ≠ 0 ∧ t^k = 1 := by
  have prim := Complex.isPrimitiveRoot_exp m hm
  let z := Units.mk0 _ (prim.ne_zero hm)
  have pz : IsPrimitiveRoot z m := IsPrimitiveRoot.coe_units_iff.mp prim
  obtain ⟨t,ht⟩ := rootInTorus (z / x) ha
  refine ⟨t, by rw [ht,mul_div_cancel,pz.eq_orderOf], m*n*a.natAbs,
    mul_ne_zero (mul_ne_zero hm hn) (Int.natAbs_ne_zero.mpr ha), liftOrder ?_⟩
  rw [ht,div_pow,pow_mul,pz.pow_eq_one,one_pow,mul_comm m n,pow_mul,hx,one_pow,div_one]

variable {ι : Type}

/-- Exact converse to the effective count, in the parameterization by
a torsion translate of a one-parameter subgroup. -/
theorem torsionDichotomy (F : TorusEquation ι) :
    F.torsionPoints.Finite ↔ F.noTorsionCoset := by
  refine ⟨?_,fun h => (effectiveTorusCount F h).1⟩
  intro hf x y n hn hx hy a b hab
  by_contra! h
  let size (P : ℂˣ × ℂˣ) := orderOf P.1 + orderOf P.2
  obtain ⟨m,hm⟩ := (hf.image size).bddAbove
  have bound (t : ℂˣ) (k : ℕ) (hk : k ≠ 0) (ht : t^k = 1) :
      orderOf (x*t^a) + orderOf (y*t^b) ≤ m := by
    have aux (z : ℂˣ) (hz : z^n = 1) (c : ℤ) : (z*t^c)^(n*k) = 1 := by
      rw [mul_pow, pow_mul z, hz, one_pow, one_mul, mul_comm n k, pow_mul, ← zpow_natCast (t^c),
        ← zpow_mul, zpow_mul', zpow_natCast, ht, one_zpow, one_pow]
    exact hm ⟨(x*t^a,y*t^b),⟨h t,n*k,mul_ne_zero hn hk,aux x hx a,aux y hy b⟩,rfl⟩
  rcases hab with ha|hb
  · obtain ⟨t,e,k,hk,ht⟩ := torsionParameter hn hx ha (m+1) (by omega)
    have := bound t k hk ht
    omega
  · obtain ⟨t,e,k,hk,ht⟩ := torsionParameter hn hy hb (m+1) (by omega)
    have := bound t k hk ht
    omega

/-- A finite progression of shifts characterizes the coset obstruction:
on a torsion translate one can move to a point of infinite order and
all shifts congruent to one modulo the base order stay on that translate. -/
theorem shiftInvariance (F : TorusEquation ι) (t₀ : ℂˣ)
    (ht₀ : ∀ m : ℕ, m ≠ 0 → t₀^m ≠ 1) :
    F.noTorsionCoset ↔
    ∀ (x y : ℂˣ) (d : ℕ), d ≠ 0 →
      (∀ j < F.terms.card, F.atPoint (x^(1+j*d)) (y^(1+j*d)) = 0) →
      ∃ m : ℕ, m ≠ 0 ∧ x^m = 1 ∧ y^m = 1 := by
  refine ⟨fun hn _ _ _ hd h => progressionRigidity F hn hd h,?_⟩
  intro hr x y n hn hx hy a b hab
  by_contra! h
  have step (z : ℂˣ) (hz : z^n = 1) (c : ℤ) (j : ℕ) :
      (z*t₀^c)^(1+j*n) = z*(t₀^(1+j*n))^c := by
    have e : z^(1+j*n) = z := by rw [pow_add, pow_one, mul_comm j n, pow_mul,hz,one_pow,mul_one]
    rw [mul_pow,e,← zpow_natCast (t₀^c), ← zpow_mul, zpow_mul', zpow_natCast]
  obtain ⟨m,hm,p,q⟩ := hr (x*t₀^a) (y*t₀^b) n hn (fun j _ => by
    rw [step x hx,step y hy]; exact h _)
  have rigid (z : ℂˣ) (hz : z^n = 1) (c : ℤ) (hc : c ≠ 0)
      (hp : (z*t₀^c)^m = 1) : False := by
    apply ht₀ (n*m*c.natAbs) (mul_ne_zero (mul_ne_zero hn hm) (Int.natAbs_ne_zero.mpr hc))
    apply liftOrder
    have e : (z*t₀^c)^(n*m) = 1 := by rw [mul_comm n m, pow_mul, hp, one_pow]
    rwa [mul_pow, pow_mul z, hz, one_pow, one_mul] at e
  exact hab.elim (fun ha => rigid x hx a ha p) (fun hb => rigid y hy b hb q)

#print axioms torsionParameter
#print axioms torsionDichotomy
#print axioms shiftInvariance

end EffectiveMordellLangAndChabauty
