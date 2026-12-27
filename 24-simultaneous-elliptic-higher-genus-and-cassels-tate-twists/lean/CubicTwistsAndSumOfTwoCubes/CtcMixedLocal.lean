module
public import CubicTwistsAndSumOfTwoCubes.CtcPrimeDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

lemma half_integer {x : ℚ} {m : ℤ} (h : 2*x^3 = m) : ∃ u : ℤ, 2*u^3 = m := by
  have e : x^3 = Rat.divInt m 2 := by rw [Rat.divInt_eq_div]; push_cast; linarith
  have hd : x.den^3 ∣ 2 := by
    rw [← Rat.den_pow,e]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ (↑(2:ℕ)))
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have he : x.den = 1 := by
    have hl := x.den_pos
    by_contra he
    have h' := Nat.pow_le_pow_left (by omega : 2 ≤ x.den) 3
    omega
  rw [← (Rat.den_eq_one_iff _).mp he] at h
  exact ⟨x.num,by exact_mod_cast h⟩

lemma five_local {a b c : ℤ} (e : b^3-5*a^3=2*c^3) : 3 ∣ a ∧ 3 ∣ b := by
  have h := congrArg (fun k : ℤ => (k:ZMod 9)) e
  push_cast at h
  have aux : ∀ i j k : ZMod 9, j^3-5*i^3=2*k^3 → 3*i=0 ∧ 3*j=0 := by decide +kernel
  obtain ⟨ha,hb⟩ := aux _ _ _ h
  have had : (9:ℤ) ∣ 3*a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast; exact ha)
  have hbd : (9:ℤ) ∣ 3*b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast; exact hb)
  omega

lemma seven_local {a b c : ℤ} (e : b^3-7*a^3=2*c^3) : 7 ∣ a ∧ 7 ∣ b := by
  have h := congrArg (fun k : ℤ => (k:ZMod 7)) e
  push_cast at h
  have aux : ∀ i j : ZMod 7, i^3=2*j^3 → i=0 ∧ j=0 := by decide +kernel
  rw [show (7:ZMod 7)=0 by decide,zero_mul,sub_zero] at h
  obtain ⟨hb,hc⟩ := aux _ _ h
  have hbd : (7:ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hb
  have hcd : (7:ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hc
  refine ⟨?_,hbd⟩
  obtain ⟨v,rfl⟩ := hbd
  obtain ⟨w,rfl⟩ := hcd
  have hd : (7:ℤ) ∣ a^3 := ⟨7*(v^3-2*w^3), by linarith⟩
  exact (show Prime (7:ℤ) by norm_num).dvd_of_dvd_pow hd

lemma no_cross {p : ℕ} (hp : p=5 ∨ p=7) (x y : ℚ) : 1 - p*x^3 ≠ 2*y^3 := by
  intro e
  have eq : 2*(y*x.den)^3 = (((x.den:ℤ)^3-p*x.num^3 : ℤ):ℚ) := by
    push_cast
    rw [← Rat.mul_den_eq_num]
    linear_combination -(x.den:ℚ)^3 * e
  obtain ⟨z,hz⟩ := half_integer eq
  have hc : IsCoprime x.num (x.den : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced)
  rcases hp with rfl|rfl
  · obtain ⟨ha,hb⟩ := five_local hz.symm
    exact (by decide : ¬IsUnit (3:ℤ)) (hc.isUnit_of_dvd' ha hb)
  · obtain ⟨ha,hb⟩ := seven_local hz.symm
    exact (by decide : ¬IsUnit (7:ℤ)) (hc.isUnit_of_dvd' ha hb)

lemma ratio_obstruction {p : ℕ} (hp : p=5 ∨ p=7) {d e : ℚ}
    (hd : d ≠ 0) (he : e ≠ 0) (hn : e-d = 2*p) (hw : ∃ w : ℚ, e*d=w^3)
    (x : ℚ) : d/e ≠ p*x^3 := by
  intro h
  obtain ⟨w,hw⟩ := hw
  have hx : x ≠ 0 := by intro hx; simp [hx,hd,he] at h
  apply no_cross hp x (w/(e*x))
  rw [← h,div_pow,← hw,mul_pow]
  rw [div_eq_iff he] at h
  have hh : (e-d)*e*x^3 = 2*d := by rw [hn];linarith
  field_simp
  linarith

lemma supported_cube {p : ℕ} (hp : p=5 ∨ p=7) {d e : ℚ}
    (hd : d ≠ 0) (he : e ≠ 0) (hn : e-d = 2*p) (hw : ∃ w : ℚ, e*d=w^3)
    (hv : ∀ q : ℕ, q.Prime → p ≠ q → (3:ℤ) ∣ padicValRat q (d/e)) :
    ∃ x : ℚ, d/e=x^3 := by
  have hp0 : (p:ℚ) ≠ 0 := by rcases hp with rfl|rfl <;> norm_num
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
  have haux (q : ℕ) (hq : q.Prime) (hne : p ≠ q) : padicValRat q (p:ℚ) = 0 := by
    rw [padicValRat.of_nat,← Nat.factorization_def _ hq]; simp [pp.factorization,hne]
  have hval : padicValRat p (p:ℚ) = 1 := padicValRat.self pp.one_lt
  have hcase : (3:ℤ) ∣ padicValRat p (d/e) ∨
      (3:ℤ) ∣ padicValRat p (d/e)-1 ∨ (3:ℤ) ∣ -(padicValRat p (d/e))-1 := by omega
  rcases hcase with h|h|h
  · apply rational_cube
    intro q hq
    by_cases e : p=q
    · rwa [← e]
    exact hv q hq e
  · exfalso
    have H : ∃ z : ℚ, d/e/p=z^3 := by
      apply rational_cube
      intro q hq
      let : Fact q.Prime := ⟨hq⟩
      rw [padicValRat.div (div_ne_zero hd he) hp0]
      by_cases E : p=q
      · rwa [← E,hval]
      rw [haux _ hq E,sub_zero]; exact hv q hq E
    obtain ⟨z,hz⟩ := H
    exact ratio_obstruction hp hd he hn hw z (by rw [mul_comm]; exact (div_eq_iff hp0).mp hz)
  · exfalso
    have H : ∃ z : ℚ, (d/e)⁻¹/p=z^3 := by
      apply rational_cube
      intro q hq
      let : Fact q.Prime := ⟨hq⟩
      rw [padicValRat.div (inv_ne_zero (div_ne_zero hd he)) hp0,padicValRat.inv]
      by_cases E : p=q
      · rwa [← E,hval]
      rw [haux _ hq E,sub_zero]; exact dvd_neg.mpr (hv q hq E)
    obtain ⟨z,hz⟩ := H
    apply ratio_obstruction hp (neg_ne_zero.mpr he) (neg_ne_zero.mpr hd)
      (by linarith) (by simpa [mul_comm] using hw) z
    rw [neg_div_neg_eq,mul_comm]
    simpa using (div_eq_iff hp0).mp hz

end CubicTwistsAndSumOfTwoCubes
