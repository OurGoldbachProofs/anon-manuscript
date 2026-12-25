import GfeReciprocity.DescentCore
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GfeReciprocity.Descent

variable {a b c n r s k : ℕ}

theorem numeratorPower (v : ℚ) (h : Even n) :
    (v.num.natAbs : ℚ) ^ n = v ^ n * (v.den : ℚ) ^ n := by
  have he : (v.num.natAbs : ℚ) = |(v.num : ℚ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [he, h.pow_abs, ← mul_pow, Rat.mul_den_eq_num]

theorem integralPower {A B : ℕ} (v : ℚ) (hn : 2 ≤ n) (hv : Even n)
    (hc : Squarefree c) (he : (A : ℚ) = B + c * v ^ n) :
    A = B + c * v.num.natAbs ^ n := by
  have hi : A * v.den ^ n = B * v.den ^ n + c * v.num.natAbs ^ n := by
    have h : (A : ℚ) * v.den ^ n = B * (v.den : ℚ) ^ n +
        c * (v.num.natAbs : ℚ) ^ n := by
      rw [he, numeratorPower v hv]
      ring
    exact_mod_cast h
  have hd : v.den ^ n ∣ A * v.den ^ n := dvd_mul_left _ _
  rw [hi, Nat.dvd_add_right (dvd_mul_left _ B)] at hd
  have hd' := ((v.reduced.symm.pow_left n).pow_right n).dvd_mul_right.mp hd
  have hden := Nat.isUnit_iff.mp (hc v.den ((squareDiv (dvd_refl v.den) hn).trans hd'))
  simpa [hden] using hi

/-- Clear denominators with weights (1,1,2), normalizing the first two
coordinates using the reduced fraction Y/X. -/
theorem rationalObstruction (cert : Certificate a b c n) (hn : 2 ≤ n) (hev : Even n)
    {X Y Z : ℚ} (hx : X ≠ 0) (hz : Z ≠ 0) :
    a * X ^ (2*n) - b * Y ^ (2*n) ≠ c * Z ^ n := by
  intro he
  let u := Y / X
  let v := Z * ((u.den : ℚ) / X) ^ 2
  have hd : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have hv : v ≠ 0 := mul_ne_zero hz (pow_ne_zero _ (div_ne_zero hd hx))
  have hv' : v.num.natAbs ≠ 0 := fun h =>
    hv (Rat.zero_of_num_zero (Int.natAbs_eq_zero.mp h))
  apply integerObstruction cert hn u.reduced.symm hv'
  apply integralPower v hn hev cert.cSquarefree
  push_cast
  rw [numeratorPower u (even_two_mul n)]
  have he' : (a : ℚ) * X ^ (2*n) = b * Y ^ (2*n) + c * Z ^ n := by
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp he
  have h : (a : ℚ) = b * u ^ (2*n) + c * (Z ^ n / X ^ (2*n)) := by
    dsimp only [u]
    rw [div_pow]
    field_simp
    exact he'
  rw [h, show v ^ n = (Z ^ n / X ^ (2*n)) * (u.den : ℚ) ^ (2*n) by
    dsimp only [v]; rw [mul_pow, ← pow_mul, div_pow]; ring]
  ring

/-- The global statement has no restrictions on the multipliers r,s,k. -/
theorem allMultipliers (cert : Certificate a b c n) (hn : 2 ≤ n) (hev : Even n)
    (r s k : ℕ) {x y z : ℚ} (hx : x ≠ 0) (hz : z ≠ 0) :
    a * x ^ (2*n*r) - b * y ^ (2*n*s) ≠ c * z ^ (n*k) := by
  rw [mul_comm (2*n) r, mul_comm (2*n) s, mul_comm n k, pow_mul, pow_mul y, pow_mul z]
  exact rationalObstruction cert hn hev (pow_ne_zero _ hx) (pow_ne_zero _ hz)

theorem quarticDescent (cert : Certificate a b c 2) (r s k : ℕ)
    {x y z : ℚ} (hx : x ≠ 0) (hz : z ≠ 0) :
    a * x ^ (4*r) - b * y ^ (4*s) ≠ c * z ^ (2*k) :=
  allMultipliers cert le_rfl even_two r s k hx hz

theorem quarticCertificate : Certificate 17 97 46 2 := by
  have hf : (17*97 : ℕ).primeFactorsList = [17,97] := by
    decide +kernel
  constructor
  · rw [Nat.squarefree_iff_minSqFac]
    decide +kernel
  · rw [Nat.squarefree_iff_minSqFac]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [hf]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl) <;> decide +kernel
  · rw [hf]
    decide +kernel

theorem quarticSeed (r s k : ℕ) {x y z : ℚ} (hx : x ≠ 0) (hz : z ≠ 0) :
    17 * x ^ (4*r) - 97 * y ^ (4*s) ≠ 46 * z ^ (2*k) := by
  simpa using quarticDescent quarticCertificate r s k (y := y) hx hz

theorem crtExponent {m l : ℕ} (hm : 0 < m) (h : m.Coprime l) :
    ∃ u : ℕ, m ∣ u+1 ∧ l ∣ u := by
  obtain ⟨u, hu, hu'⟩ := Nat.chineseRemainder h (m-1) 0
  refine ⟨u, Nat.modEq_zero_iff_dvd.mp ?_, Nat.modEq_zero_iff_dvd.mp hu'⟩
  have h1 := hu.add_right 1
  rw [Nat.sub_add_cancel hm] at h1
  exact h1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)

theorem weightedCRT (hr : 0 < r) (hs : 0 < s) (hk : Odd k)
    (hrs : r.Coprime s) (hrk : r.Coprime k) (hsk : s.Coprime k) :
    ∃ u v w : ℕ, (r ∣ u+1 ∧ r ∣ v ∧ r ∣ w) ∧ (s ∣ u ∧ s ∣ v+1 ∧ s ∣ w) ∧
      (k ∣ 2*u ∧ k ∣ 2*v ∧ k ∣ 2*w+1) := by
  obtain ⟨u, hu, hdu⟩ := crtExponent hr (hrs.mul_right hrk)
  obtain ⟨v, hv, hdv⟩ := crtExponent hs (hrs.symm.mul_right hsk)
  obtain ⟨w', hw, hdw⟩ := crtExponent hk.pos
    ((Nat.coprime_two_right.mpr hk).mul_right (hrk.symm.mul_right hsk.symm))
  obtain ⟨m, rfl⟩ := hdw
  refine ⟨u, v, r*s*m, ⟨hu, (dvd_mul_right _ _).trans hdv,
    (dvd_mul_right _ _).trans (dvd_mul_right _ _)⟩,
    ⟨(dvd_mul_right _ _).trans hdu, hv, (dvd_mul_left _ _).trans (dvd_mul_right _ _)⟩, ?_⟩
  rw [mul_assoc] at hw
  exact ⟨dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans hdu) _,
    dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans hdv) _, hw⟩

theorem monomialRoot {F : Type*} [CommMonoid F] (X Y Z : F)
    {u v w : ℕ} (h : r ∣ u ∧ r ∣ v ∧ r ∣ w) :
    ∃ t, t ^ r = X ^ u * Y ^ v * Z ^ w := by
  rcases h with ⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨l, rfl⟩⟩
  refine ⟨X^i * Y^j * Z^l, ?_⟩
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm i, mul_comm j, mul_comm l]

/-- The same argument works in every field, including every completion. -/
theorem localAdjustment {F : Type*} [Field F] (hr : 0 < r) (hs : 0 < s)
    (hk : Odd k) (hrs : r.Coprime s) (hrk : r.Coprime k) (hsk : s.Coprime k)
    {A B C X Y Z : F} (hx : X ≠ 0) (hy : Y ≠ 0) (hz : Z ≠ 0)
    (he : A * X ^ (2*n) - B * Y ^ (2*n) = C * Z ^ n) :
    ∃ x y z : F, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
      A * x ^ (2*n*r) - B * y ^ (2*n*s) = C * z ^ (n*k) := by
  obtain ⟨u, v, w, h₁, h₂, h₃⟩ := weightedCRT hr hs hk hrs hrk hsk
  obtain ⟨x, ex⟩ := monomialRoot X Y Z h₁
  obtain ⟨y, ey⟩ := monomialRoot X Y Z h₂
  obtain ⟨z, ez⟩ := monomialRoot X Y Z h₃
  let t := X^u * Y^v * Z^w
  have ht : t ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))
    (pow_ne_zero _ hz)
  have Hx : x^r = t * X := by rw [ex, pow_succ]; dsimp only [t]; ring
  have Hy : y^s = t * Y := by rw [ey, pow_succ]; dsimp only [t]; ring
  have Hz : z^k = t^2 * Z := by
    rw [ez, pow_succ, mul_comm 2 u, mul_comm 2 v, mul_comm 2 w, pow_mul, pow_mul, pow_mul]
    dsimp only [t]
    ring
  refine ⟨x, y, z, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact mul_ne_zero ht hx (Hx.symm.trans (zero_pow hr.ne'))
  · rintro rfl
    exact mul_ne_zero ht hy (Hy.symm.trans (zero_pow hs.ne'))
  · rintro rfl
    exact mul_ne_zero (pow_ne_zero _ ht) hz (Hz.symm.trans (zero_pow hk.pos.ne'))
  · rw [mul_comm (2*n) r, mul_comm (2*n) s, mul_comm n k, pow_mul, pow_mul y, pow_mul z,
      Hx, Hy, Hz, mul_pow, mul_pow, mul_pow, ← pow_mul]
    linear_combination t^(2*n) * he

#print axioms numeratorPower
#print axioms integralPower
#print axioms rationalObstruction
#print axioms allMultipliers
#print axioms quarticDescent
#print axioms quarticCertificate
#print axioms quarticSeed
#print axioms crtExponent
#print axioms weightedCRT
#print axioms monomialRoot
#print axioms localAdjustment

end GfeReciprocity.Descent
