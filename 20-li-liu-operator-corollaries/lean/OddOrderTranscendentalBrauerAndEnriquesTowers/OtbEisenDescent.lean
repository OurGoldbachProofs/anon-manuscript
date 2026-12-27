import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbEisenPrimes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers

namespace Eisen

def IsCubeAt (D p : ℕ) : Prop := ∃ c : ZMod p, c^3 = (D : ZMod p)

def Balanced (D : ℕ) (z : E) : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 1 → ∀ a : E, a.norm = p →
    ¬ IsCubeAt D p → 3 ∣ multiplicity a z

variable {D p : ℕ} {z a b : E}

lemma root_prim [Fact p.Prime] (hp : p ≠ 3) (ρ : E →+* ZMod p) :
    IsPrimitiveRoot (ρ w) 3 := by
  have hc : ρ w ^ 3 = 1 := by rw [← map_pow,w_cube,map_one]
  have he : ρ w ≠ 1 := by
    intro h
    have e := congrArg ρ w_sq
    rw [map_add,map_add,map_pow,map_one,map_zero,h] at e
    have e3 : ((3:ℕ):ZMod p) = 0 := by push_cast; linear_combination e
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp e3))
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) hc
  intro i hi hi'
  interval_cases i
  · simpa using he
  · intro h
    rw [show 3 = 2+1 from rfl,pow_succ,h,one_mul] at hc
    exact he hc

lemma inert_divides [hp : Fact p.Prime] (h3 : p ≠ 3) (hi : p % 3 ≠ 1)
    (h : p ∣ size z) : (p:E) ∣ z := by
  have hn : (p:ℤ) ∣ z.norm := Int.natAbs_dvd_natAbs.mp (by simpa [size] using h)
  by_cases hy : (z.im:ZMod p) = 0
  · have hx : (z.re:ZMod p) = 0 := by simpa [hy] using norm_mod hn
    exact divides_int ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy)
  obtain ⟨ρ,_⟩ := getRoot hn hy
  have g := root_prim h3 ρ
  have hm := g.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one (g.ne_zero (by decide)))
  have := hp.out.two_le
  omega

lemma prime_above [Fact p.Prime] (ha : a.norm = p) (h : p ∣ size z) :
    a ∣ z ∨ star a ∣ z := by
  have hn : (p:ℤ) ∣ z.norm := Int.natAbs_dvd_natAbs.mp (by simpa [size] using h)
  have hd : a ∣ z*star z := by
    rw [← norm_star_mul]
    apply dvd_trans (b := (a.norm:E))
    · rw [norm_star_mul]
      exact dvd_mul_right _ _
    rw [ha]
    exact map_dvd (Int.castRingHom E) hn
  rcases (primeNorm ha).dvd_or_dvd hd with h|⟨u,hu⟩
  · exact Or.inl h
  exact Or.inr ⟨star u,by simpa [mul_comm] using congrArg star hu⟩

lemma size_of_norm (hn : a.norm = p) : size a = p := by simp [size,hn]

lemma unit_cases (h : size z = 1) :
    z = 1 ∨ z = -1 ∨ z = w ∨ z = -w ∨ z = w^2 ∨ z = -(w^2) := by
  have he : z.norm = 1 := by
    have hn : z ≠ 0 := by intro e; simp [e,size] at h
    have := norm_pos hn
    unfold size at h
    omega
  rw [norm_eq] at he
  have hx : -1 ≤ z.re ∧ z.re ≤ 1 := by
    have h1 : z.re^2 ≤ 1 := by nlinarith [sq_nonneg (z.re - 2*z.im)]
    constructor <;> nlinarith
  have hy : -1 ≤ z.im ∧ z.im ≤ 1 := by
    have h1 : z.im^2 ≤ 1 := by nlinarith [sq_nonneg (2*z.re-z.im)]
    constructor <;> nlinarith
  rcases z with ⟨r,i⟩
  change r^2 - r*i + i^2 = 1 at he
  change -1 ≤ r ∧ r ≤ 1 at hx
  change -1 ≤ i ∧ i ≤ 1 at hy
  obtain ⟨h1,h2⟩ := hx
  obtain ⟨h3,h4⟩ := hy
  interval_cases r <;> interval_cases i <;> first | decide | norm_num at he

lemma Balanced.cube (D : ℕ) (a : E) : Balanced D (a^3) := by
  intro p hp _ u hu _
  have : Fact p.Prime := ⟨hp⟩
  rw [multiplicity_pow (primeNorm hu)]
  exact dvd_mul_right _ _

lemma Balanced.quotient (hz : a*b ≠ 0) (h : Balanced D (a*b))
    (h' : Balanced D a) : Balanced D b := by
  intro p hp hp' u hu hc
  have : Fact p.Prime := ⟨hp⟩
  have e := h p hp hp' u hu hc
  rw [multiplicity_mul (primeNorm hu) (finite_mult hu hz)] at e
  exact (Nat.dvd_add_iff_right (h' p hp hp' u hu hc)).mpr e

lemma Balanced.single (hp : p.Prime) (hn : a.norm = p)
    (hc : p % 3 = 1 → IsCubeAt D p) : Balanced D a := by
  intro q hq he b hb hnc
  rw [multiplicity_eq_zero_of_not_dvd]
  · exact dvd_zero _
  intro d
  have hd := map_dvd QuadraticAlgebra.norm d
  rw [hn,hb] at hd
  have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (by exact_mod_cast hd)
  exact hnc (eq.symm ▸ hc (eq ▸ he))

lemma Balanced.inert (hp : p.Prime) (h : p % 3 ≠ 1) : Balanced D (p:E) := by
  intro q hq he b hb _
  rw [multiplicity_eq_zero_of_not_dvd]
  · exact dvd_zero _
  intro d
  have hd := map_dvd QuadraticAlgebra.norm d
  rw [hb,QuadraticAlgebra.norm_natCast] at hd
  have e := (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (hq.dvd_of_dvd_pow (n := 2) (by exact_mod_cast hd))
  exact h (e ▸ he)

end Eisen

end OddOrderTranscendentalBrauerAndEnriquesTowers
