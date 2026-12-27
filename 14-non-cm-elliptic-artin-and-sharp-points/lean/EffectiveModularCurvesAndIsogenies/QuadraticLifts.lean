module
public import EffectiveModularCurvesAndIsogenies.EllipticSymbols

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
/-- The two elliptic fixed-line equations use b = 0 and b = 1. -/
def fixedForm {R : Type*} [CommRing R] (b : ℕ) (x : R) := x^2 + b*x + 1

noncomputable def fixedCount (b n : ℕ) := Nat.card {x : ZMod n // fixedForm b x = 0}

theorem form_residue {R S : Type*} [CommRing R] [CommRing S] (b : ℕ) (x : R)
    (f : R →+* S) : f (fixedForm b x) = fixedForm b (f x) := by
  simp [fixedForm]

theorem fixed_crt {m n : ℕ} (b : ℕ) (hc : m.Coprime n) :
    fixedCount b (m*n) = fixedCount b m * fixedCount b n := by
  let e := ZMod.chineseRemainder hc
  unfold fixedCount
  rw [← Nat.card_prod]
  refine Nat.card_congr (Equiv.trans (Equiv.subtypeEquiv e.toEquiv ?_) Equiv.subtypeProdEquivProd)
  intro x
  rw [← e.injective.eq_iff]
  simp [fixedForm, Prod.ext_iff]

theorem fixed_empty_of_dvd {m n : ℕ} (b : ℕ) (hm : m ∣ n)
    (h : ∀ x : ZMod m, fixedForm b x ≠ 0) : fixedCount b n = 0 := by
  have : IsEmpty {x : ZMod n // fixedForm b x = 0} := by
    constructor
    rintro ⟨x,hx⟩
    let f := ZMod.castHom hm (ZMod m)
    exact h (f x) (by rw [← form_residue, hx, map_zero])
  simp [fixedCount]

variable {p e : ℕ} [hp : Fact p.Prime]

theorem residue_unit (he : 0 < e) (x : ZMod (p^e))
    (h : (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)) x ≠ 0) : IsUnit x := by
  generalize hy : x.val = y
  have hxy : (y : ZMod (p^e)) = x := hy ▸ ZMod.natCast_zmod_val x
  rw [← hxy, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff] at h
  rw [← hxy]
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out he).mpr h

theorem residue_nilpotent (he : 0 < e) (x : ZMod (p^e))
    (h : (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)) x = 0) : x^e = 0 := by
  obtain ⟨y,rfl⟩ : ∃ y : ℕ, (y : ZMod (p^e)) = x := ⟨x.val, ZMod.natCast_zmod_val x⟩
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow_of_dvd h e

/-- A Newton correction squares the error without choosing digits. -/
theorem lift_simple_fixed (b : ℕ) (he : 0 < e) (a : ZMod p)
    (ha : fixedForm b a = 0) (hs : 2*a+b ≠ 0) :
    ∃ x : ZMod (p^e), fixedForm b x = 0 ∧
      (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)) x = a := by
  let f := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  suffices h : ∀ k : ℕ, 0 < k → ∀ x : ZMod (p^e), f x = a → (fixedForm b x)^k = 0 →
      ∃ z, fixedForm b z = 0 ∧ f z = a by
    have eq : f a.val = a := by rw [map_natCast, ZMod.natCast_zmod_val]
    exact h e he a.val eq (residue_nilpotent he _ (by
      change f _ = _
      rw [form_residue, eq, ha]))
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro x hx heq
    by_cases hk' : k = 0
    · exact ⟨x,by simpa [hk'] using heq,hx⟩
    have hu : IsUnit (2*x+b) := residue_unit he _ (by
      change f _ ≠ _
      rw [map_add, map_mul, map_ofNat, hx, map_natCast]
      exact hs)
    obtain ⟨u,hu⟩ := hu.exists_right_inv
    apply ih (by omega) (x - fixedForm b x * u)
    · rw [map_sub, map_mul, form_residue, hx, ha, zero_mul, sub_zero]
    · have hc : fixedForm b (x - fixedForm b x * u) = fixedForm b x ^ 2 * u^2 := by
        unfold fixedForm
        linear_combination -(x^2+b*x+1)*hu
      rw [hc, mul_pow, ← pow_mul]
      have hz : fixedForm b x ^ (2*k) = 0 := pow_eq_zero_of_le (by omega) heq
      rw [hz, zero_mul]

theorem fixed_prime_power (b : ℕ) (he : 0 < e)
    (simple : ∀ a : ZMod p, fixedForm b a = 0 → 2*a+b ≠ 0) :
    fixedCount b (p^e) = fixedCount b p := by
  let f := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  let r : {x : ZMod (p^e) // fixedForm b x = 0} → {a : ZMod p // fixedForm b a = 0} :=
    fun x => ⟨f x.val, by rw [← form_residue, x.property, map_zero]⟩
  refine Nat.card_congr (Equiv.ofBijective r ⟨?_,?_⟩)
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    have heq : f x = f y := congrArg Subtype.val h
    have hu : IsUnit (x+y+b) := residue_unit he _ (by
      change f _ ≠ _
      rw [map_add, map_add, map_natCast, heq, ← two_mul]
      exact simple _ (by rw [← form_residue, hy, map_zero]))
    apply Subtype.ext
    change x = y
    apply hu.mul_right_cancel
    unfold fixedForm at hx hy
    linear_combination hx - hy
  · rintro ⟨a,ha⟩
    obtain ⟨x,hx,h⟩ := lift_simple_fixed b he a ha (simple a ha)
    exact ⟨⟨x,hx⟩,Subtype.ext h⟩

#print axioms form_residue
#print axioms fixed_crt
#print axioms fixed_empty_of_dvd
#print axioms residue_unit
#print axioms residue_nilpotent
#print axioms lift_simple_fixed
#print axioms fixed_prime_power
end EffectiveModularCurvesAndIsogenies
