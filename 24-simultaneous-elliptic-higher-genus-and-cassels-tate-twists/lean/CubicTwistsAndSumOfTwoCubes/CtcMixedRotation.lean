module
public import CubicTwistsAndSumOfTwoCubes.CtcMixedLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

lemma supported_at_two {p : ℕ} (hp : p=5 ∨ p=7) {d e : ℚ}
    (hd : d ≠ 0) (he : e ≠ 0) (hn : e-d = 2*p) (hw : ∃ w : ℚ, e*d=w^3)
    (h2 : (3:ℤ) ∣ padicValRat 2 (d/e)) : ∃ z : ℚ, d/e=z^3 := by
  apply supported_cube hp hd he hn hw
  intro q hq hne
  by_cases h : q = 2
  · rwa [h]
  let : Fact q.Prime := ⟨hq⟩
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
  have hn0 : e-d ≠ 0 := by rw [hn];have := pp.pos; positivity
  have hv : padicValRat q (e-d) = 0 := by
    rw [hn, ← show ((2*p:ℕ):ℚ) = 2*(p:ℚ) by push_cast; rfl,
      padicValRat.of_nat,← Nat.factorization_def _ hq,
      Nat.factorization_mul (by decide) pp.ne_zero]
    simp [Nat.prime_two.factorization,pp.factorization,hne,Ne.symm h]
  obtain ⟨w,hw⟩ := hw
  have ho := outside_support hd he hn0 hq hv (by
    rw [← padicValRat.mul he hd,hw,padicValRat.pow]
    exact dvd_mul_right _ _)
  rw [padicValRat.div hd he]
  exact dvd_sub ho.2 ho.1

lemma supported_shift {p : ℕ} (hp : p=5 ∨ p=7) {d e : ℚ}
    (hd : d ≠ 0) (he : e ≠ 0) (hn : e-d = 2*p) (hw : ∃ w : ℚ, e*d=w^3)
    (h2 : (3:ℤ) ∣ padicValRat 2 (-(2*p:ℚ)/d)) : ∃ z : ℚ, -(2*p:ℚ)/d=z^3 := by
  let a := -(2*p:ℚ)^2/e
  let b := d*(2*p:ℚ)/e
  have hp0 : (0:ℚ) < p := by rcases hp with rfl|rfl <;> norm_num
  have hr : -(2*p:ℚ)/d = a/b := by unfold a b; field_simp
  rw [hr] at h2 ⊢
  apply supported_at_two hp (d := a) (e := b) _ _ _ _ h2
  · unfold a; exact div_ne_zero (neg_ne_zero.mpr (by positivity)) he
  · unfold b; positivity
  · unfold a b; field_simp; nlinarith
  obtain ⟨w,hw⟩ := hw
  refine ⟨-(w*(2*p:ℚ)/e),?_⟩
  unfold a b
  rw [neg_pow,div_pow,mul_pow w,← hw]
  field_simp

lemma mixed_rotation {p : ℕ} (hp : p=5 ∨ p=7) {d e : ℚ}
    (hd : d ≠ 0) (he : e ≠ 0) (hn : e-d = 2*p) (hw : ∃ w : ℚ, e*d=w^3) :
    (∃ z : ℚ, d/e=z^3) ∨ (∃ z : ℚ, -(2*p:ℚ)/d=z^3) ∨ (∃ z : ℚ, e/(2*p)=z^3) := by
  have vp : padicValRat 2 (2*p) = 1 := by
    rw [← show ((2*p:ℕ):ℚ) = 2*(p:ℚ) by push_cast; rfl,
      padicValRat.of_nat,← Nat.factorization_def _ Nat.prime_two]
    rcases hp with rfl|rfl <;> decide +kernel
  have hc : (3:ℤ) ∣ padicValRat 2 e + padicValRat 2 d := by
    obtain ⟨w,hw⟩ := hw
    rw [← padicValRat.mul he hd,hw,padicValRat.pow]
    exact dvd_mul_right _ _
  have hp0 : (0:ℚ) < p := by rcases hp with rfl|rfl <;> norm_num
  have hn0 := neg_ne_zero.mpr (show (2*p:ℚ) ≠ 0 by positivity)
  have ht : padicValRat 2 d % 3 = 0 ∨ padicValRat 2 d % 3 = 1 ∨ padicValRat 2 d % 3 = 2 := by omega
  rcases ht with ht|ht|ht
  · left
    apply supported_at_two hp hd he hn hw
    rw [padicValRat.div hd he]; omega
  · right; left
    apply supported_shift hp hd he hn hw
    rw [padicValRat.div hn0 hd,padicValRat.neg]; omega
  · right; right
    obtain ⟨z,hz⟩ := supported_shift hp (neg_ne_zero.mpr he) (neg_ne_zero.mpr hd)
      (by linarith) (by simpa [mul_comm] using hw) (by
        rw [padicValRat.div hn0 (neg_ne_zero.mpr he),padicValRat.neg,padicValRat.neg];omega)
    rw [neg_div_neg_eq] at hz
    exact ⟨z⁻¹,by rw [inv_pow,← hz,inv_div]⟩

lemma mixed_second {p : ℕ} (hp : p=5 ∨ p=7) : SecondLift (2*p) := by
  intro s he h
  have hp0 : (0:ℚ) < p := by rcases hp with rfl|rfl <;> norm_num
  have h₁ : s+1 ≠ 0 := by intro e; apply he; rw [show s = -1 by linarith]; norm_num
  have h₂ : s-1 ≠ 0 := by intro e; apply he; rw [show s = 1 by linarith]; norm_num
  have hl := dual_level he h
  obtain ⟨w,hw⟩ := hl
  push_cast at hw
  have h' := mixed_rotation hp (d := p*(s-1)) (e := p*(s+1)) (by positivity)
    (by positivity) (by ring) ⟨w/4,by linarith⟩
  rw [show p*(s-1)/(p*(s+1)) = (s-1)/(s+1) by field_simp,
    show -(2*p:ℚ)/(p*(s-1)) = -2/(s-1) by field_simp,
    show p*(s+1)/(2*p) = (s+1)/2 by field_simp] at h'
  obtain ⟨t,ht,hl',eq,z,hz⟩ := rotate h' he (dual_level he h)
  obtain ⟨r,rfl⟩ := first_inverse ht hz
  have hr : r^2 ≠ 1 := by
    intro h1
    apply ht
    apply sub_eq_zero.mp
    rw [first_norm,h1]
    norm_num
  exact ⟨r,rational_level hr hl',hr,eq⟩

end CubicTwistsAndSumOfTwoCubes
