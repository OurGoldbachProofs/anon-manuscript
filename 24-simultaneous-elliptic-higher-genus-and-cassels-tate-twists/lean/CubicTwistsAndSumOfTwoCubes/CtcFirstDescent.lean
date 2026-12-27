module
public import CubicTwistsAndSumOfTwoCubes.CtcPrimitive
public import CubicTwistsAndSumOfTwoCubes.CtcEisenstein
public import CubicTwistsAndSumOfTwoCubes.CtcValuation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

lemma prime_coprime {n p : ℕ} (hs : single p n) {x a : ℤ} (hd : (p:ℤ) ∣ a)
    (hc : IsCoprime x a) : IsCoprime x n := by
  obtain ⟨z,hz⟩ := hd
  rw [hz] at hc
  rcases hs.2.1 with rfl|rfl
  · exact hc.of_mul_right_left
  rw [Nat.cast_pow]
  exact hc.of_mul_right_left.pow_right

lemma split_norm {a b c A B f : ℤ} {n p : ℕ} (hs : single p n)
    (he : a^3+b^3=n*c^3) (hc : IsCoprime a b)
    (hAB : IsCoprime A B) (hb : 3 ∣ B) (hf : f=1 ∨ f=3)
    (hN : f*(A^2-A*B+B^2) = a^2-a*b+b^2) :
    ∃ u v : ℤ, A=u^3-3*u*v^2+v^3 ∧ B=3*u*v*(u-v) := by
  let N := A^2-A*B+B^2
  have h3 : IsCoprime N 3 := by
    have h : IsCoprime N B := by
      rw [show N = (B-A)*B+A^2 by unfold N; ring]
      exact hAB.pow_left.mul_add_right_left _
    obtain ⟨z,hz⟩ := hb
    rw [hz] at h
    exact h.of_mul_right_left
  have hb' : IsCoprime N b := by
    have h : IsCoprime (f*N) b := by
      rw [show f*N = (b-a)*b+a^2 by linear_combination hN]
      exact hc.pow_left.mul_add_right_left _
    exact h.of_mul_left_right
  have hS : IsCoprime N (a+b) := by
    have h := (h3.mul_right (hb'.pow_right (n := 2))).neg_right.mul_add_right_right f
    rw [show f*N+ -(3*b^2) = (a+b)*(a-2*b) by linear_combination hN] at h
    exact h.of_mul_right_left
  have hNn := prime_coprime hs (prime_on_sum hs he) hS
  have hF : IsCoprime N f := by
    rcases hf with rfl|rfl
    · exact isCoprime_one_right
    exact h3
  have eq : N*(f*(a+b)) = n*c^3 := by
    calc
      _ = (a^2-a*b+b^2)*(a+b) := by rw [← hN]; ring
      _ = _ := by rw [← he]; ring
  have hd : (n:ℤ) ∣ f*(a+b) := hNn.symm.dvd_of_dvd_mul_left (by rw [eq]; exact dvd_mul_right _ _)
  obtain ⟨m,hm⟩ := hd
  have hm' := hF.mul_right hS
  rw [hm] at hm' eq
  let K := CyclotomicField 3 ℚ
  let : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
  let hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  let : NumberField K := IsCyclotomicExtension.numberField {3} ℚ _
  refine eisenstein_split hζ hAB hb h3 ⟨m,c,hm'.of_mul_right_right,?_⟩
  have hn := (single_free hs).1
  apply mul_left_cancel₀ (by positivity : (n:ℤ) ≠ 0)
  change (n:ℤ)*(N*m) = _
  rw [← eq]
  ring

lemma ratio_shape {a b c : ℤ} {n p : ℕ} (hs : single p n)
    (he : a^3+b^3=n*c^3) (hc : IsCoprime a b) :
    ∃ U V : ℤ, (4*(a+b) = U*(U^2-9*V^2) ∧ 4*(a-b) = -3*V*(U^2-V^2)) ∨
      (-4*(a-b) = U*(U^2-9*V^2) ∧ -4*(a+b) = 9*V*(U^2-V^2)) := by
  rcases (mod_three_lift hs.2.2.2 hc he).2 with h|h
  · have hab : IsCoprime b (b-a) := by
      simpa [sub_eq_add_neg] using hc.symm.neg_right.mul_add_left_right 1
    obtain ⟨u,v,e,g⟩ := split_norm hs he hc hab h (f := 1) (.inl rfl) (by ring)
    exact ⟨2*u-v,v,.inl ⟨by linarith,by linarith⟩⟩
  obtain ⟨k,hk⟩ := h
  have hbk : IsCoprime b (-3*k) := by
    have h : IsCoprime b (a+b) := by simpa [add_comm] using hc.symm.mul_add_left_right 1
    rw [hk,show 9*k = -3*(-3*k) by ring] at h
    exact h.of_mul_right_right
  have hab : IsCoprime (2*(-3*k)+b) (-3*k) := hbk.mul_add_right_left _
  obtain ⟨u,v,e,g⟩ := split_norm hs he hc hab (by exact ⟨-k,by ring⟩) (f := 3) (.inr rfl)
    (by rw [show a = 9*k-b by linarith]; ring)
  exact ⟨2*u-v,v,.inr ⟨by linarith,by linarith⟩⟩

lemma shape_to_second {a b u v : ℚ} (hne : a+b ≠ 0)
    (h : 4*(a+b) = u*(u^2-9*v^2) ∧ 4*(a-b) = -3*v*(u^2-v^2) ∨
     -4*(a-b) = u*(u^2-9*v^2) ∧ -4*(a+b) = 9*v*(u^2-v^2)) :
    ∃ s : ℚ, s^2 ≠ 1 ∧ (a-b)/(a+b) = second s := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hu : u ≠ 0 := by intro e; rw [e] at h₁; apply hne; linarith
    have hv : (-3*v/u)^2 ≠ 1 := by
      intro e
      field_simp at e
      apply hne
      linear_combination h₁/4 - u*e/4
    refine ⟨-3*v/u,hv,?_⟩
    rw [second,div_eq_div_iff hne (mul_ne_zero (by decide) (sub_ne_zero.mpr hv))]
    field_simp
    grind +ring
  · have hv : v ≠ 0 := by intro e; rw [e] at h₂; apply hne; linarith
    have hu : (u/v)^2 ≠ 1 := by
      intro e
      field_simp at e
      apply hne
      nlinarith [congrArg (fun z => v*z) e]
    refine ⟨u/v,hu,?_⟩
    rw [second,div_eq_div_iff hne (mul_ne_zero (by decide) (sub_ne_zero.mpr hu))]
    field_simp
    grind +ring

theorem inverse_second {p n : ℕ} (hs : single p n) {x y : ℚ} (hy : y ≠ 0) (he : x^3+y^3=n) :
    ∃ s : ℚ, s^2 ≠ 1 ∧ (x-y)/(x+y) = second s := by
  obtain ⟨a,b,c,hc,e,hne,hr⟩ := primitive_ratio (single_free hs) hy he
  obtain ⟨u,v,h⟩ := ratio_shape hs e hc
  rw [hr]
  exact shape_to_second (u := u) (v := v) hne (by exact_mod_cast h)

end CubicTwistsAndSumOfTwoCubes
