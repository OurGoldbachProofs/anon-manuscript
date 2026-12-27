import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Family

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

/- In a cyclic residue group, the characters of a and b lie on one
of the ℓ+1 lines. The two zero-residue cases are handled separately. -/
omit [Fact p.Prime] in
theorem exponents (a b : ℕ) :
    ℓ ∣ b ∨ ∃ i : Fin ℓ, ℓ ∣ a + b * i.val := by
  by_cases hb : ℓ ∣ b
  · exact Or.inl hb
  have hu : (b : ZMod ℓ) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).mp hb
  let z := -(a : ZMod ℓ) / b
  refine Or.inr ⟨⟨z.val,z.val_lt⟩, (ZMod.natCast_eq_zero_iff ..).mp ?_⟩
  change ((a + b * z.val : ℕ) : ZMod ℓ) = 0
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,mul_div_cancel₀ _ hu,add_neg_cancel]

theorem local_cover (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ x : ZMod p, x^ℓ = b) ∨ ∃ (i : Fin ℓ) (x : ZMod p), x^ℓ = a*b^i.val := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  obtain ⟨u,hu⟩ := (Submonoid.mem_powers_iff ..).mp (hg (Units.mk0 a ha))
  obtain ⟨v,hv⟩ := (Submonoid.mem_powers_iff ..).mp (hg (Units.mk0 b hb))
  have eu : g.val^u = a := by simpa using congrArg Units.val hu
  have ev : g.val^v = b := by simpa using congrArg Units.val hv
  rcases exponents (ℓ := ℓ) u v with ⟨j,hj⟩ | ⟨i,j,hj⟩
  · exact Or.inl ⟨g.val^j, by rw [← pow_mul,mul_comm,hj.symm,ev]⟩
  · refine Or.inr ⟨i,g.val^j,?_⟩
    rw [← pow_mul,mul_comm,hj.symm,pow_add,pow_mul,eu,ev]

omit [Fact ℓ.Prime] in
theorem hensel_power (a x : ℤ_[p]) (n : ℕ)
    (h : ‖x^n-a‖ < ‖(n : ℤ_[p])*x^(n-1)‖^2) :
    ∃ u : ℚ_[p], u^n = (a : ℚ_[p]) := by
  let f : Polynomial ℤ_[p] := Polynomial.X^n - Polynomial.C a
  have hd : Polynomial.aeval x (Polynomial.derivative f) = (n : ℤ_[p])*x^(n-1) := by
    simp [f,Polynomial.derivative_pow]
  have hf (y : ℤ_[p]) : Polynomial.aeval y f = y^n-a := by simp [f]
  obtain ⟨z,hz,_⟩ := hensels_lemma (F := f) (a := x) (by rwa [hd,hf])
  exact ⟨z, by rw [← PadicInt.coe_pow, sub_eq_zero.mp ((hf z).symm.trans hz)]⟩

omit [Fact ℓ.Prime] in
theorem residue_zero {x : ℤ_[p]} : PadicInt.toZMod x = 0 ↔ ¬IsUnit x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
  rfl

theorem tame_root (h : p ≠ ℓ) (a : ℤ) (ha : (a : ZMod p) ≠ 0)
    (x : ZMod p) (hx : x^ℓ = a) : ∃ u : ℚ_[p], u^ℓ = a := by
  have hl : (ℓ : ZMod p) ≠ 0 := fun e => h
    ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp ((ZMod.natCast_eq_zero_iff ..).mp e))
  have hu : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (Fact.out : ℓ.Prime).ne_zero] at hx
    exact ha hx.symm
  have hv : IsUnit ((ℓ : ℤ_[p]) * (x.val : ℤ_[p])^(ℓ-1)) := by
    by_contra hn
    apply mul_ne_zero hl (pow_ne_zero (ℓ-1) hu)
    simpa only [map_mul,map_pow,map_natCast,ZMod.natCast_zmod_val] using residue_zero.mpr hn
  have he : PadicInt.toZMod ((x.val : ℤ_[p])^ℓ - (a : ℤ_[p])) = 0 := by
    rw [map_sub,map_pow,map_natCast,ZMod.natCast_zmod_val,map_intCast,hx,sub_self]
  have H := hensel_power (p := p) a x.val ℓ (by
    rw [PadicInt.isUnit_iff.mp hv,one_pow]
    exact PadicInt.not_isUnit_iff.mp (residue_zero.mp he))
  simpa using H

omit [Fact p.Prime] in
theorem wild_root (a : ℕ) (ha : ℓ^3 ∣ a) : ∃ u : ℚ_[ℓ], u^ℓ = (a : ℚ_[ℓ])+1 := by
  have he : (1 : ℤ_[ℓ])^ℓ - (a+1) ∈ RingHom.ker (PadicInt.toZModPow (p := ℓ) 3) := by
    rw [RingHom.mem_ker]
    simp [show (a : ZMod (ℓ^3)) = 0 from (ZMod.natCast_eq_zero_iff ..).mpr ha]
  rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at he
  have H := hensel_power (p := ℓ) (a+1) 1 ℓ (by
    rw [one_pow (ℓ-1),mul_one,PadicInt.norm_p]
    apply he.trans_lt
    have ht : 1 < (ℓ : ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
    rw [zpow_neg, zpow_natCast, ← inv_pow, pow_succ _ 2]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (inv_lt_one_of_one_lt₀ ht)
      (by positivity : 0 < (ℓ : ℝ)⁻¹ ^ 2))
  simpa using H

end Family
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
