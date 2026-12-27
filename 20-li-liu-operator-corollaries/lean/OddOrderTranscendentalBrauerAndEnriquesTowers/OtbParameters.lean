import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Family

/-- The two auxiliary primes have the same nonzero character, normalized to one.
The coefficient c fixes two simple valuations and the wild congruence. -/
structure Data (ℓ : ℕ) where
  r : ℕ
  s : ℕ
  t : ℕ
  c : ℕ
  hr : r.Prime
  hs : s.Prime
  ht : t.Prime
  hrank : 2 * ℓ ∣ r - 1
  hsunit : ¬r ∣ s
  hst : t ≡ s [MOD r]
  hchar : s ^ ((r-1)/ℓ) % r ≠ 1 % r
  hw : ℓ^3 ∣ c
  hleft : c ≡ s [MOD s^2]
  hright : c+1 ≡ t [MOD t^2]

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem parameters_exist (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (Data ℓ) := by
  have hl : ℓ.Prime := Fact.out
  obtain ⟨r,hr,hrl,h⟩ := Nat.exists_prime_gt_modEq_one ℓ
    (show 2 * ℓ ≠ 0 from mul_ne_zero (by decide) hl.ne_zero)
  let _ : Fact r.Prime := ⟨hr⟩
  have hd : 2 * ℓ ∣ r - 1 := (Nat.modEq_iff_dvd' hr.one_lt.le).mp h.symm
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod r)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hr] at hg
  have hc : (g.val.val).Coprime r := (ZMod.isUnit_iff_coprime _ _).mp
    (by rw [ZMod.natCast_zmod_val]; exact g.isUnit)
  obtain ⟨s,hrs,hs,hsg⟩ := Nat.forall_exists_prime_gt_and_modEq r hr.ne_zero hc
  obtain ⟨t,hst,ht,htg⟩ := Nat.forall_exists_prime_gt_and_modEq s hr.ne_zero hc
  have h₁ : (ℓ^3).Coprime (s^2) :=
    (((Nat.coprime_primes hl hs).mpr (hrl.trans hrs).ne).pow_left _).pow_right _
  have h₂ : (ℓ^3 * s^2).Coprime (t^2) :=
    ((((Nat.coprime_primes hl ht).mpr ((hrl.trans hrs).trans hst).ne).pow_left _).mul_left
      (((Nat.coprime_primes hs ht).mpr hst.ne).pow_left _)).pow_right _
  obtain ⟨u,hu,hu'⟩ := Nat.chineseRemainder h₁ 0 s
  obtain ⟨c,hc₁,hc₂⟩ := Nat.chineseRemainder h₂ u (t-1)
  have ht' := hc₂.add_right 1
  rw [Nat.sub_add_cancel ht.one_lt.le] at ht'
  refine ⟨⟨r,s,t,c,hr,hs,ht,hd,fun hz => hrs.ne ((Nat.prime_dvd_prime_iff_eq hr hs).mp hz),
    htg.trans hsg.symm, ?_, Nat.modEq_zero_iff_dvd.mp
      ((hc₁.of_dvd (dvd_mul_right _ _)).trans hu),
    (hc₁.of_dvd (dvd_mul_left _ _)).trans hu',ht'⟩⟩
  intro he
  have hv : (s : ZMod r) = g.val := ((ZMod.natCast_eq_natCast_iff ..).mpr hsg).trans
    (ZMod.natCast_zmod_val _)
  have he' : g ^ ((r-1)/ℓ) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, ← hv, ← Nat.cast_pow, Units.val_one,
      ← Nat.cast_one (R := ZMod r), ZMod.natCast_eq_natCast_iff]
    exact he
  have hv' := orderOf_dvd_iff_pow_eq_one.mpr he'
  rw [hg] at hv'
  have hlr : ℓ ≤ r-1 := by omega
  exact (Nat.div_lt_self (Nat.sub_pos_of_lt hr.one_lt) hl.one_lt).not_ge
    (Nat.le_of_dvd (Nat.div_pos hlr hl.pos) hv')

def coefficient (D : Data ℓ) (L : List ℕ) : ℕ :=
  D.c + ℓ^3 * D.s^2 * D.t^2 * (L.prod)

variable (D : Data ℓ) (L : List ℕ)

omit [Fact ℓ.Prime] in
theorem coefficient_pos : 0 < coefficient D L := by
  have hs := D.hs.pos
  have hc : 0 < D.c := by
    by_contra! he
    have h := D.hleft
    rw [Nat.eq_zero_of_le_zero he] at h
    have hf := Nat.modEq_zero_iff_dvd.mp h.symm
    exact (show D.s < D.s^2 by nlinarith [D.hs.two_le]).not_ge (Nat.le_of_dvd hs hf)
  exact Nat.add_pos_left hc _

omit [Fact ℓ.Prime] in
theorem coefficient_mod : coefficient D L ≡ D.c [MOD ℓ^3 * D.s^2 * D.t^2] := by
  have h := (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_right (ℓ^3 * D.s^2 * D.t^2) (L.prod))).add_left D.c
  simpa only [coefficient,add_zero] using h

omit [Fact ℓ.Prime] in
theorem wild : ℓ^3 ∣ coefficient D L :=
  ((coefficient_mod D L).dvd_iff (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mpr D.hw

theorem simple_order {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hc : a ≡ p [MOD p^2]) : multiplicity p a = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h₁ := one_le_multiplicity_of_dvd ha.ne'
    ((hc.dvd_iff (dvd_pow_self p (by decide : 2 ≠ 0))).mpr dvd_rfl)
  have h₂ : ¬2 ≤ multiplicity p a := by
    rw [← multiplicity_dvd_iff_le ha.ne', hc.dvd_iff dvd_rfl]
    exact fun h => (show p < p^2 by nlinarith [hp.two_le]).not_ge
      (Nat.le_of_dvd hp.pos h)
  omega

omit [Fact ℓ.Prime] in
theorem left_order : multiplicity D.s (coefficient D L) = 1 :=
  simple_order D.hs (coefficient_pos D L)
    (((coefficient_mod D L).of_dvd
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).trans D.hleft)

omit [Fact ℓ.Prime] in
theorem right_order : multiplicity D.t (coefficient D L+1) = 1 :=
  simple_order D.ht (Nat.succ_pos _)
    ((((coefficient_mod D L).of_dvd (dvd_mul_left _ _)).add_right 1).trans D.hright)

omit [Fact ℓ.Prime] in
theorem left_unit : multiplicity D.s (coefficient D L+1) = 0 := by
  let _ : Fact D.s.Prime := ⟨D.hs⟩
  have h := (dvd_iff_multiplicity_ne_zero (p := D.s) (coefficient_pos D L).ne').mpr
    (by rw [left_order]; decide)
  by_contra he
  exact D.hs.not_dvd_one ((Nat.dvd_add_iff_right h).mpr
    ((dvd_iff_multiplicity_ne_zero (Nat.succ_ne_zero _)).mpr he))

end Family
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
