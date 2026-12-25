import OddLogs
import OddWild
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace OddHilbert

variable {p r s k : ℕ}

theorem crtExponent {m l : ℕ} (hm : 0 < m) (h : m.Coprime l) :
    ∃ u : ℕ, m ∣ u+1 ∧ l ∣ u := by
  obtain ⟨u, hu, hu'⟩ := Nat.chineseRemainder h (m-1) 0
  refine ⟨u, Nat.modEq_zero_iff_dvd.mp ?_, Nat.modEq_zero_iff_dvd.mp hu'⟩
  have h1 := hu.add_right 1
  rw [Nat.sub_add_cancel hm] at h1
  exact h1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)

theorem homogeneousCRT (hr : 0 < r) (hs : 0 < s) (hk : 0 < k)
    (hrs : r.Coprime s) (hrk : r.Coprime k) (hsk : s.Coprime k) :
    ∃ u v w : ℕ, (r ∣ u+1 ∧ r ∣ v ∧ r ∣ w) ∧ (s ∣ u ∧ s ∣ v+1 ∧ s ∣ w) ∧
      (k ∣ u ∧ k ∣ v ∧ k ∣ w+1) := by
  obtain ⟨u, hu, hdu⟩ := crtExponent hr (hrs.mul_right hrk)
  obtain ⟨v, hv, hdv⟩ := crtExponent hs (hrs.symm.mul_right hsk)
  obtain ⟨w, hw, hdw⟩ := crtExponent hk (hrk.symm.mul_right hsk.symm)
  exact ⟨u, v, w, ⟨hu, (dvd_mul_right _ _).trans hdv, (dvd_mul_right _ _).trans hdw⟩,
    ⟨(dvd_mul_right _ _).trans hdu, hv, (dvd_mul_left _ _).trans hdw⟩,
    ⟨(dvd_mul_left _ _).trans hdu, (dvd_mul_left _ _).trans hdv, hw⟩⟩

theorem monomialRoot {F : Type*} [CommMonoid F] (X Y Z : F)
    {u v w : ℕ} (h : r ∣ u ∧ r ∣ v ∧ r ∣ w) :
    ∃ t, t ^ r = X ^ u * Y ^ v * Z ^ w := by
  rcases h with ⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨l, rfl⟩⟩
  refine ⟨X^i * Y^j * Z^l, ?_⟩
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm i, mul_comm j, mul_comm l]

/-- Homogeneous diagonal equations allow the exponent adjustment over each
completion. The common power p may be any natural number. -/
theorem localAdjustment {F : Type*} [Field F] (hr : 0 < r) (hs : 0 < s)
    (hk : 0 < k) (hrs : r.Coprime s) (hrk : r.Coprime k) (hsk : s.Coprime k)
    {A B C X Y Z : F} (hx : X ≠ 0) (hy : Y ≠ 0) (hz : Z ≠ 0)
    (he : A * X ^ p + B * Y ^ p = C * Z ^ p) :
    ∃ x y z : F, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
      A * x ^ (p*r) + B * y ^ (p*s) = C * z ^ (p*k) := by
  obtain ⟨u, v, w, h₁, h₂, h₃⟩ := homogeneousCRT hr hs hk hrs hrk hsk
  obtain ⟨x, ex⟩ := monomialRoot X Y Z h₁
  obtain ⟨y, ey⟩ := monomialRoot X Y Z h₂
  obtain ⟨z, ez⟩ := monomialRoot X Y Z h₃
  let t := X^u * Y^v * Z^w
  have ht : t ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))
    (pow_ne_zero _ hz)
  have Hx : x^r = t * X := by rw [ex, pow_succ]; dsimp only [t]; ring
  have Hy : y^s = t * Y := by rw [ey, pow_succ]; dsimp only [t]; ring
  have Hz : z^k = t * Z := by rw [ez, pow_succ]; dsimp only [t]; ring
  refine ⟨x, y, z, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact mul_ne_zero ht hx (Hx.symm.trans (zero_pow hr.ne'))
  · rintro rfl
    exact mul_ne_zero ht hy (Hy.symm.trans (zero_pow hs.ne'))
  · rintro rfl
    exact mul_ne_zero ht hz (Hz.symm.trans (zero_pow hk.ne'))
  · rw [mul_comm p r, mul_comm p s, mul_comm p k, pow_mul, pow_mul y, pow_mul z,
      Hx, Hy, Hz, mul_pow, mul_pow, mul_pow]
    linear_combination t^p * he

abbrev primeData (p : ℕ) (left : List Entry) (rows : List Row) : Prop :=
  p.Prime ∧ (∀ a ∈ left, a.q.Prime) ∧ ∀ r ∈ rows, ∀ a ∈ r.right, a.q.Prime

theorem primes3 : primeData 3 left3 rows3 := by decide +kernel
theorem primes5 : primeData 5 left5 rows5 := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem primes7 : primeData 7 left7 rows7 := by
  norm_num [primeData, left7, rows7]

theorem fieldPowerInjective (F : Type*) [Field F] [Fintype F] (hp : p ≠ 0)
    (hc : p.Coprime (Fintype.card F - 1)) : Function.Injective (fun x : F => x^p) := by
  classical
  intro x y he
  change x^p = y^p at he
  by_cases hx : x = 0
  · rw [hx, zero_pow hp] at he
    exact hx.trans (eq_zero_of_pow_eq_zero he.symm).symm
  by_cases hy : y = 0
  · rw [hy, zero_pow hp] at he
    exact (eq_zero_of_pow_eq_zero he).trans hy.symm
  have hu : (Nat.card Fˣ).Coprime p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
    exact hc.symm
  have H : Units.mk0 x hx = Units.mk0 y hy := by
    apply hu.pow_left_bijective.injective
    exact Units.ext (by simpa using he)
  exact congrArg Units.val H

theorem leftRoot {a : Entry} {A : ℕ} (hp : p.Prime) (hq : a.q.Prime)
    (ha : valid p A a) (hc : p.Coprime (a.q - 1))
    {u : ℕ} (hu : u^p % a.q = A % a.q) : u % a.q = a.t := by
  have : Fact a.q.Prime := ⟨hq⟩
  have ht := ha.2.2.1
  have he : ((u^p : ℕ) : ZMod a.q) = ((a.t^p : ℕ) : ZMod a.q) :=
    (CharP.natCast_eq_natCast _ a.q).mpr (hu.trans ha.2.2.2.1.symm)
  rw [Nat.cast_pow, Nat.cast_pow] at he
  have hi := fieldPowerInjective (ZMod a.q) hp.ne_zero (by rw [ZMod.card]; exact hc)
  exact Eq.trans ((CharP.natCast_eq_natCast _ a.q).mp (hi he)) (Nat.mod_eq_of_lt ht)

/-- The second chart has no admissible residue. Every admissible residue
in the first chart has an explicitly checked representative with unequal logs. -/
def exclusion (p A B L R : ℕ) (left : List Entry) (rows : List Row) : Prop :=
  primeData p left rows ∧
  (∀ a ∈ left, ∀ u : ℕ, u^p % a.q = A % a.q → u % a.q = a.t) ∧
  (∀ m : ℕ, fieldWeight p left m ↔ m = L) ∧ L ≠ R ∧
  (∀ j : ℕ, j < p → ¬wild p A B 1 (j*p : ℕ)) ∧
  ∀ i : ℕ, i < p*p → wild p A B i 1 →
    ∃ r ∈ rows, r.i = i ∧ remainder p (r.u - r.v*i) = 0 ∧ Nat.gcd p r.v = 1 ∧
      (∀ m : ℕ, fieldWeight p r.right m ↔ m = R) ∧
      ¬ ∃ m : ℕ, fieldWeight p left m ∧ fieldWeight p r.right m

theorem exclusion_of_certificate {A B L R : ℕ} {left : List Entry} {rows : List Row}
    (hp : primeData p left rows) (hc : certificate p A B L R left rows) :
    exclusion p A B L R left rows := by
  obtain ⟨_, _, _, hinv, hfirst, hsecond, _, hl, hL, hne, hr⟩ := hc
  have leftExact (m : ℕ) : fieldWeight p left m ↔ m = L := by
    rw [fieldWeight_iff hp.1 hinv (fun a ha => (hl a ha).1) hp.2.1, hL, eq_comm]
  refine ⟨hp, ?_, leftExact, hne, ?_, ?_⟩
  · intro a ha u hu
    exact leftRoot hp.1 (hp.2.1 a ha) (hl a ha).1 (hl a ha).2.2.1 hu
  · intro j hj hw
    have hmem : j ∈ secondChart p A B :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hj, decide_eq_true hw⟩
    rw [hsecond] at hmem
    exact List.not_mem_nil hmem
  · intro i hi hw
    have hmem : i ∈ firstChart p A B :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true hw⟩
    rw [hfirst] at hmem
    obtain ⟨r, hm, he⟩ := List.mem_map.mp hmem
    have rightExact (m : ℕ) : fieldWeight p r.right m ↔ m = R := by
      rw [fieldWeight_iff hp.1 hinv (fun a ha => ((hr r hm).2.2.2.2.1 a ha).1) (hp.2.2 r hm),
        (hr r hm).2.2.2.2.2, eq_comm]
    refine ⟨r, hm, he, ?_, (hr r hm).2.1, rightExact, ?_⟩
    · rw [← he]; exact (hr r hm).2.2.1
    rintro ⟨m, h₁, h₂⟩
    exact hne (((leftExact m).mp h₁).symm.trans ((rightExact m).mp h₂))

theorem cubic : exclusion 3 3 20 0 2 left3 rows3 := exclusion_of_certificate primes3 table3
theorem quintic : exclusion 5 2 13 1 3 left5 rows5 := exclusion_of_certificate primes5 table5
theorem septic : exclusion 7 2 5 0 3 left7 rows7 := exclusion_of_certificate primes7 table7


/-- A primitive integral solution must select a checked row. The denominator
v may be greater than one. In that case x v ≡ y u is the needed congruence. -/
def obstruction (p A B L R : ℕ) (left : List Entry) (rows : List Row) : Prop :=
  ∀ x y z : ℤ, IsCoprime x y → x^p - A*y^p = B*z^p →
    IsUnit (y : ZMod (p*p)) ∧ IsUnit (z : ZMod (p*p)) ∧
    ∃ r ∈ rows, (x*r.v ≡ y*r.u [ZMOD ↑(p*p)]) ∧ Nat.gcd p r.v = 1 ∧
      fieldWeight p left L ∧ fieldWeight p r.right R ∧
      ¬ ∃ m, fieldWeight p left m ∧ fieldWeight p r.right m

theorem integral_obstruction {A B L R : ℕ} {left : List Entry} {rows : List Row}
    (hg : guard p A B) (hc : exclusion p A B L R left rows) :
    obstruction p A B L R left rows := by
  intro x y z hxy he
  obtain ⟨hp, _, hL, _, _, h⟩ := hc
  obtain ⟨hy, hz, i, hi, hw, hx⟩ := integral_normalize hp.1 hg hxy he
  obtain ⟨r, hr, _, hu, hv, hR, hne⟩ := h i hi hw
  refine ⟨hy, hz, r, hr, ?_, hv, (hL _).mpr rfl, (hR _).mpr rfl, hne⟩
  have hmod : r.u ≡ (r.v : ℤ)*i [ZMOD ↑(p*p)] := by
    unfold remainder at hu
    have hpos : (0 : ℤ) < ↑(p*p) := by exact_mod_cast Nat.mul_pos hp.1.pos hp.1.pos
    have hzero := Int.emod_nonneg (r.u - ↑(r.v*i)) hpos.ne'
    rw [Int.toNat_eq_zero] at hu
    have hd := Int.dvd_of_emod_eq_zero (le_antisymm hu hzero)
    rw [Nat.cast_mul] at hd
    exact (Int.modEq_iff_dvd.mpr hd).symm
  refine (hx.mul_right (r.v : ℤ)).trans ?_
  rw [mul_assoc, mul_comm (i : ℤ)]
  exact (hmod.mul_left y).symm

/-- In the quotient by p², the comparison element is y times the inverse
of v times (u - α v). Both comparison factors are units. -/
theorem wildRatio {x y z u : ℤ} {v A B : ℕ}
    (he : x^p - A*y^p = B*z^p) (hx : x*v ≡ y*u [ZMOD ↑(p*p)])
    (hz : IsUnit (z : ZMod (p*p))) (hB : Nat.gcd B (p*A) = 1) (hv : Nat.gcd p v = 1)
    {F : Type*} [CommRing F] [CharP F (p*p)] {α : F} (hα : α^p = A) :
    ∃ w : F, w*v = 1 ∧ (x : F) - α*y = y*w*((u : F) - α*v) ∧
      IsUnit ((x : F) - α*y) ∧ IsUnit ((u : F) - α*v) := by
  let f := ZMod.castHom (dvd_refl (p*p)) F
  have hcp : B.Coprime p := (show B.Coprime (p*A) from hB).of_dvd_right (dvd_mul_right _ _)
  have hcv : v.Coprime p := (show p.Coprime v from hv).symm
  have hB' : IsUnit (B : F) := by
    simpa using ((ZMod.isUnit_iff_coprime B (p*p)).mpr (hcp.mul_right hcp)).map f
  have hv' : IsUnit (v : F) := by
    simpa using ((ZMod.isUnit_iff_coprime v (p*p)).mpr (hcv.mul_right hcv)).map f
  have hz' : IsUnit (z : F) := by simpa using hz.map f
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv'.mp hv'
  have hu := (CharP.intCast_eq_intCast F (p*p)).mpr hx
  push_cast at hu
  have hr : (x : F) - α*y = y*w*((u : F) - α*v) := by
    linear_combination w*hu - ((x:F) - α*y)*hw
  have hβ : IsUnit ((x : F) - α*y) := by
    have he' := congrArg (Int.cast : ℤ → F) he
    push_cast at he'
    obtain ⟨d, hd⟩ := sub_dvd_pow_sub_pow (x : F) (α*y) p
    rw [mul_pow, hα, he'] at hd
    exact isUnit_of_mul_isUnit_left (hd ▸ hB'.mul (hz'.pow p))
  refine ⟨w, hw, hr, hβ, ?_⟩
  rw [hr] at hβ
  exact isUnit_of_mul_isUnit_right hβ

theorem cubicObstruction : obstruction 3 3 20 0 2 left3 rows3 := integral_obstruction guard3 cubic
theorem quinticObstruction : obstruction 5 2 13 1 3 left5 rows5 := integral_obstruction guard5 quintic
theorem septicObstruction : obstruction 7 2 5 0 3 left7 rows7 := integral_obstruction guard7 septic

#print axioms integral_obstruction
#print axioms wildRatio
#print axioms cubicObstruction
#print axioms quinticObstruction
#print axioms septicObstruction
#print axioms crtExponent
#print axioms homogeneousCRT
#print axioms monomialRoot
#print axioms localAdjustment
#print axioms primes3
#print axioms primes5
#print axioms primes7
#print axioms fieldPowerInjective
#print axioms leftRoot
#print axioms exclusion_of_certificate
#print axioms cubic
#print axioms quintic
#print axioms septic
end OddHilbert
