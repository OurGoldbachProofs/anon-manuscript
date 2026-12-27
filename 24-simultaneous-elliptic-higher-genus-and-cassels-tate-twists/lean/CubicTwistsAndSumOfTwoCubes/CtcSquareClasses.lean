module
public import CubicTwistsAndSumOfTwoCubes.CtcValuation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

lemma unique_minimum {p : ℕ} [Fact p.Prime] {x y z : ℚ} (hx : x ≠ 0)
    (h : padicValRat p x < padicValRat p y) (h' : padicValRat p x < padicValRat p z)
    (hy : y ≠ 0) (hz : z ≠ 0) :
    padicValRat p (x+y+z) = padicValRat p x := by
  have hs : x+y ≠ 0 := by
    intro he
    have := congrArg (padicValRat p) (show x = -y by linarith)
    rw [padicValRat.neg] at this
    omega
  have ev := padicValRat.add_eq_of_lt hs hx hy h
  have he : x+y+z ≠ 0 := by
    intro he
    have := congrArg (padicValRat p) (show x+y = -z by linarith)
    rw [padicValRat.neg] at this
    omega
  exact (padicValRat.add_eq_of_lt he hs hz (by omega)).trans ev

lemma outside_three {p : ℕ} [hp : Fact p.Prime] (he : p ≠ 3) :
    padicValRat p 3 = 0 ∧ padicValRat p 27 = 0 := by
  have nd : ¬p ∣ 3 := by
    intro h
    rcases (Nat.dvd_prime Nat.prime_three).mp h with h|h
    · exact hp.out.ne_one h
    exact he h
  have h : padicValRat p 3 = 0 := by
    have e : multiplicity p (3 : ℕ) = 0 :=
      by_contra fun h => nd (Nat.multiplicity_dvd_of_ne_zero h)
    simpa using (show padicValRat p ((3:ℕ):ℚ) = 0 by rw [padicValRat.of_nat,e]; rfl)
  exact ⟨h, by rw [show (27:ℚ) = 3^3 by norm_num,padicValRat.pow,h,mul_zero]⟩

lemma valuation_middle {p : ℕ} [Fact p.Prime] {x b : ℚ} (a : ℤ)
    (ha : a ≠ 0) (hx : x ≠ 0) (hb : b ≠ 0) (hv : padicValRat p b = 0)
    (h : padicValRat p x < 0) :
    padicValRat p (x+a+b/x) = padicValRat p x := by
  apply unique_minimum hx _ _ (by exact_mod_cast ha) (div_ne_zero hb hx)
  · rw [padicValRat.of_int]; omega
  · rw [padicValRat.div hb hx,hv]; omega

lemma square_or_three {x y b : ℚ} (a : ℤ) (ha : a ≠ 0) (hp : 0 < x)
    (hb : b = 27 ∨ b = -27) (he : x+a+b/x = y^2) :
    (∃ s : ℚ, x = s^2) ∨ (∃ s : ℚ, x = 3*s^2) := by
  have evenAway (p : ℕ) (pp : p.Prime) (h3 : p ≠ 3) : Even (padicValRat p x) := by
    let : Fact p.Prime := ⟨pp⟩
    have hb0 : b ≠ 0 := by rcases hb with rfl|rfl <;> decide
    have hv : padicValRat p b = 0 := by
      rcases hb with rfl|rfl
      · exact (outside_three h3).2
      · rw [padicValRat.neg]; exact (outside_three h3).2
    rcases lt_trichotomy (padicValRat p x) 0 with h|h|h
    · have e := valuation_middle a ha hp.ne' hb0 hv h
      rw [he,padicValRat.pow] at e
      exact ⟨padicValRat p y,by omega⟩
    · exact ⟨0,by omega⟩
    · have ev := padicValRat.div hb0 hp.ne' (p := p)
      have e := valuation_middle a ha (div_ne_zero hb0 hp.ne') hb0 hv (by omega)
      rw [show b/(b/x) = x by field_simp, show b/x+a+x = x+a+b/x by ring,he,padicValRat.pow] at e
      exact ⟨-padicValRat p y,by omega⟩
  by_cases h3 : Even (padicValRat 3 x)
  · left
    apply IsSquare.exists_sq
    refine Rat.isSquare_iff_even_factorization.mpr ⟨hp.le,fun p pp => ?_⟩
    by_cases h : p = 3
    · rwa [h]
    exact evenAway p pp h
  right
  have hs : IsSquare (x/3) := by
    refine Rat.isSquare_iff_even_factorization.mpr ⟨by positivity,fun p pp => ?_⟩
    let : Fact p.Prime := ⟨pp⟩
    rw [padicValRat.div hp.ne' (by decide)]
    by_cases h : p = 3
    · subst p
      rw [val_three]
      rw [Int.even_iff] at h3 ⊢
      omega
    rw [(outside_three h).1,sub_zero]
    exact evenAway p pp h
  obtain ⟨s,hs⟩ := hs.exists_sq _
  exact ⟨s, by linarith⟩

lemma square_swap {x y : ℚ} (hx : 0 < x) (he : x+9+27/x = y^2) :
    ∃ s : ℚ, s ≠ 0 ∧ s^2+9+27/s^2 = y^2 := by
  rcases square_or_three (b := 27) 9 (by decide) hx (.inl rfl)
      (by norm_num; exact he : x+((9:ℤ):ℚ)+27/x = y^2) with ⟨s,hs⟩|⟨s,hs⟩
  · exact ⟨s,by rintro rfl; linarith,by rw [← hs,he]⟩
  have hn : s ≠ 0 := by rintro rfl; linarith
  refine ⟨3/s,by positivity, ?_⟩
  rw [← he,hs]
  field_simp
  ring

end CubicTwistsAndSumOfTwoCubes
