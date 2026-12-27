import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbTwists

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Enriques
variable {K : Type*} [Field K]

theorem fixedTest {x y z : K} (h2 : (2:K) ≠ 0) (n : ¬ (x=0 ∧ y=0 ∧ z=0))
    (a : x*y+5*z^2=0) (b : 5*z^2-x^2-2*x*y-2*y^2=0)
    (c : 12*x^2+111*y^2+13*z^2=0) :
    ((157:K)=0 ∧ IsSquare (5:K)) ∨ ((821:K)=0 ∧ IsSquare (10:K)) := by
  have v : (x+y)*(x+2*y)=0 := by linear_combination a-b
  rcases mul_eq_zero.mp v with l|l
  · have e : y^2=5*z^2 := by linear_combination y*l-a
    have nz : z ≠ 0 := by
      intro hz
      have hy : y=0 := eq_zero_of_pow_eq_zero (by rw [e,hz]; ring : y^2=0)
      exact n ⟨by linear_combination l-hy,hy,hz⟩
    left
    refine ⟨mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero h2 nz)) ?_,y/z,?_⟩
    · linear_combination c-12*(x-y)*l-123*e
    · rw [← sq,div_pow,e,mul_div_cancel_right₀ _ (pow_ne_zero 2 nz)]
  have e : 2*y^2=5*z^2 := by linear_combination y*l-a
  have nz : z ≠ 0 := by
    intro hz
    have hy : y=0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (e.trans
      (by rw [hz]; ring))).resolve_left h2)
    exact n ⟨by linear_combination l-2*hy,hy,hz⟩
  right
  refine ⟨mul_right_cancel₀ (pow_ne_zero 2 nz) ?_,2*y/z,?_⟩
  · linear_combination 2*c-24*(x-2*y)*l-159*e
  · rw [← sq,div_pow,eq_div_iff (pow_ne_zero 2 nz)]
    linear_combination -2*e

set_option maxRecDepth 4096 in
theorem nonresidueLeft : ¬IsSquare (5:ZMod 157) := by
  rintro ⟨u,e⟩
  exact (by decide +kernel : ∀ i : ZMod 157, 5 ≠ i*i) u e

set_option maxRecDepth 4096 in
theorem nonresidueRight : ¬IsSquare (10:ZMod 821) := by
  rintro ⟨u,e⟩
  exact (by decide +kernel : ∀ i : ZMod 821, 10 ≠ i*i) u e

variable {d x y z : ℤ}

theorem modPrimitive (m : Model d x y z) (p : ℕ) (hp : p.Prime) :
    ¬ ((x:ZMod p)=0 ∧ (y:ZMod p)=0 ∧ (z:ZMod p)=0) := by
  simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd] using m.prim p hp

theorem support (m : Model d x y z) {p : ℕ} (hp : p.Prime) (h : (p:ℤ) ∣ d) : p ∣ 10 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hn
  have h2 : (2:ZMod p) ≠ 0 := by
    simpa using ZMod.prime_ne_zero p 2 (by rintro rfl; exact hn (by decide))
  have h5 : (5:ZMod p) ≠ 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    simpa using ZMod.prime_ne_zero p 5 (by rintro rfl; exact hn (by decide))
  obtain ⟨s,a⟩ := m.first
  obtain ⟨t,b⟩ := m.second
  obtain ⟨u,c⟩ := m.third
  have E := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h
  have f := congrArg (Int.castRingHom (ZMod p)) a.symm
  have g := congrArg (Int.castRingHom (ZMod p)) b.symm
  have l := congrArg (Int.castRingHom (ZMod p)) c.symm
  simp only [Int.coe_castRingHom,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    Int.cast_sub,E,zero_mul] at f g l
  rcases fixedTest h2 (modPrimitive m p hp) f ((mul_eq_zero.mp g).resolve_left h5) l with
    ⟨e,i⟩|⟨e,i⟩
  · have v : p=157 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 157)).mp
      ((ZMod.natCast_eq_zero_iff 157 p).mp (by simpa))
    subst p; exact nonresidueLeft i
  · have v : p=821 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 821)).mp
      ((ZMod.natCast_eq_zero_iff 821 p).mp (by simpa))
    subst p; exact nonresidueRight i

theorem fourCases (m : Model d x y z) : d=1 ∨ d=2 ∨ d=5 ∨ d=10 := by
  have hd : d.natAbs ∣ 10 := by
    rw [← Nat.prod_primeFactors_of_squarefree (Int.squarefree_natAbs.mpr m.free),
      Nat.prod_primeFactors_dvd_iff (by decide)]
    intro p h
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,
      support m (Nat.prime_of_mem_primeFactors h) (Int.natCast_dvd.mpr
        (Nat.dvd_of_mem_primeFactors h)),by decide⟩
  have h : d ∣ 10 := by rw [← Int.natAbs_dvd_natAbs]; exact hd
  have hpos := m.pos
  have l := Int.le_of_dvd (by decide) h
  interval_cases d <;> tauto
end Enriques
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
