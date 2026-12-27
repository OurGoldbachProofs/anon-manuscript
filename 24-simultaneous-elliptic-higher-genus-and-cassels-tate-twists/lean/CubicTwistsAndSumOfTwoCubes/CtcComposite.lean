module
public import CubicTwistsAndSumOfTwoCubes.CtcNormParity
public import CubicTwistsAndSumOfTwoCubes.CtcMixedRotation
public import CubicTwistsAndSumOfTwoCubes.CtcSigns

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

lemma mixed_sum_even {p : ℕ} {a b c : ℤ} (he : a^3+b^3 = ((2*p:ℕ):ℤ)*c^3) :
    2 ∣ a+b := by
  have h := congrArg (fun z : ℤ => (z:ZMod 2)) he
  push_cast at h
  have aux : ∀ x y : ZMod 2, x^3+y^3=0 → x+y=0 := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  push_cast
  exact aux _ _ (by rw [h,show (2:ZMod 2)=0 by decide];ring)

lemma five_sum {a b c : ℤ} (he : a^3+b^3 = ((2*5:ℕ):ℤ)*c^3) : 5 ∣ a+b := by
  have h := congrArg (fun z : ℤ => (z:ZMod 5)) he
  push_cast at h
  have aux : ∀ x y : ZMod 5, x^3+y^3=0 → x+y=0 := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  push_cast
  exact aux _ _ (by rw [h,show (10:ZMod 5)=0 by decide];ring)

lemma sum_nine {p : ℕ} (hp : p=5 ∨ p=7) {a b c : ℤ} (h : 3 ∣ a+b)
    (hc : IsCoprime a b) (he : a^3+b^3 = ((2*p:ℕ):ℤ)*c^3) : 9 ∣ a+b := by
  have hb : ¬3 ∣ b := fun h' => (by decide : ¬IsUnit (3:ℤ))
    (hc.isUnit_of_dvd' (by omega) h')
  have e := congrArg (fun z : ℤ => (z:ZMod 3)) he
  push_cast at e
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd (a+b) 3).mpr h
  rw [Int.cast_add] at h'
  have ec : (c:ZMod 3) = 0 := by
    have hp' : (2*(p:ZMod 3)) ≠ 0 := by rcases hp with rfl|rfl <;> decide
    have eq : (2*(p:ZMod 3))*(c:ZMod 3)^3 = 0 := by
      rw [← e,show (a:ZMod 3) = -b by linear_combination h']
      ring
    simpa [hp'] using eq
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ec
  have e27 := congrArg (fun z : ℤ => (z:ZMod 27)) he
  rw [hk] at e27
  push_cast at e27
  have aux : ∀ x y : ZMod 27, 9*y≠0 → x^3+y^3=0 → 3*(x+y)=0 := by decide +kernel
  have hm : 9*(b:ZMod 27) ≠ 0 := by
    intro hz
    have hd : (27:ℤ) ∣ 9*b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp
      (by push_cast; exact hz)
    omega
  have ht := aux a b hm (by rw [e27,mul_pow,show (3:ZMod 27)^3=0 by decide,zero_mul,mul_zero])
  have hd : (27:ℤ) ∣ 3*(a+b) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp
    (by push_cast; exact ht)
  omega

lemma mixed_norm {p : ℕ} (hp : p=5 ∨ p=7) {a b c A B f : ℤ}
    (he : a^3+b^3=((2*p:ℕ):ℤ)*c^3) (hc : IsCoprime a b)
    (hAB : IsCoprime A B) (hb : 2 ∣ B) (hb3 : p=7 → 3 ∣ B) (hf : f=1 ∨ f=3)
    (h3 : IsCoprime (normE A B) 3)
    (hN : f*normE A B = a^2-a*b+b^2) : cubeE A B := by
  let N := normE A B
  have hb' : IsCoprime N b := by
    have h : IsCoprime (f*N) b := by
      rw [show f*N = (b-a)*b+a^2 by unfold N; linear_combination hN]
      exact hc.pow_left.mul_add_right_left _
    exact h.of_mul_left_right
  have hS : IsCoprime N (a+b) := by
    have h := (h3.mul_right (hb'.pow_right (n := 2))).neg_right.mul_add_right_right f
    rw [show f*normE A B+ -(3*b^2) = (a+b)*(a-2*b) by linear_combination hN] at h
    exact h.of_mul_right_left
  have hF : IsCoprime N f := by
    rcases hf with rfl|rfl
    · exact isCoprime_one_right
    exact h3
  have hm := hF.mul_right hS
  have eq : N*(f*(a+b)) = 2*p*c^3 := by
    change normE A B*(f*(a+b)) = _
    rw [← mul_assoc,mul_comm (normE A B),hN]
    push_cast at he
    linarith
  obtain ⟨z,hz⟩ := (show 2 ∣ f*(a+b) from dvd_mul_of_dvd_right (mixed_sum_even he) _)
  rw [hz] at eq hm
  have hl : IsCoprime N z := hm.of_mul_right_right
  have eq' : N*z = p*c^3 := by linarith
  by_cases hd : (p:ℤ) ∣ z
  · obtain ⟨m,rfl⟩ := hd
    have hp0 : (p:ℤ) ≠ 0 := by rcases hp with rfl|rfl <;> norm_num
    apply real_split hAB hb h3 hl.of_mul_right_right (c := c)
    apply mul_left_cancel₀ hp0
    unfold N at eq'
    linarith
  have h7 : p = 7 := by
    rcases hp with rfl|hp
    · have ht := dvd_mul_of_dvd_right (five_sum he) f
      rw [hz] at ht
      norm_num at hd
      omega
    exact hp
  subst p
  have h' : (7:ℤ) ∣ N*z := by rw [eq'];exact dvd_mul_right _ _
  have hn : 7 ∣ N := ((show Prime (7:ℤ) by norm_num).dvd_or_dvd h').resolve_right hd
  exact (seven_block hAB hb (hb3 rfl) h3 hl hn eq').elim

lemma mixed_shape {a b c : ℤ} {p : ℕ} (hp : p=5 ∨ p=7)
    (he : a^3+b^3=((2*p:ℕ):ℤ)*c^3) (hc : IsCoprime a b) :
    ∃ U V : ℤ, (4*(a+b) = U*(U^2-9*V^2) ∧ 4*(a-b) = -3*V*(U^2-V^2)) ∨
      (-4*(a-b) = U*(U^2-9*V^2) ∧ -4*(a+b) = 9*V*(U^2-V^2)) := by
  have h2 := mixed_sum_even he
  by_cases h : 3 ∣ a+b
  · obtain ⟨k,hk⟩ := sum_nine hp h hc he
    have hbk : IsCoprime b (-3*k) := by
      have h' : IsCoprime b (a+b) := by simpa [add_comm] using hc.symm.mul_add_left_right 1
      rw [hk,show 9*k = -3*(-3*k) by ring] at h'
      exact h'.of_mul_right_right
    have hab : IsCoprime (2*(-3*k)+b) (-3*k) := hbk.mul_add_right_left _
    have h3 : IsCoprime (normE (2*(-3*k)+b) (-3*k)) 3 := by
      have h' : IsCoprime (normE (2*(-3*k)+b) (-3*k)) (-3*k) := by
        unfold normE
        convert hab.pow_left (m := 2) |>.mul_add_right_left (-3*k-(2*(-3*k)+b)) using 1
        ring
      simpa using h'.of_mul_right_left.neg_right
    obtain ⟨u,v,e,g⟩ := mixed_norm hp he hc hab (by omega) (by intros;omega)
      (f := 3) (.inr rfl) h3 (by unfold normE; rw [show a = 9*k-b by linarith];ring)
    exact ⟨2*u-v,v,.inr ⟨by linarith,by linarith⟩⟩
  have hab : IsCoprime b (b-a) := by
    simpa [sub_eq_add_neg] using hc.symm.neg_right.mul_add_left_right 1
  have h3 : IsCoprime (normE b (b-a)) 3 := by
    have e : IsCoprime (a+b) 3 := by
      rw [Int.isCoprime_iff_nat_coprime,Nat.coprime_comm]
      exact Nat.prime_three.coprime_iff_not_dvd.mpr (by rw [← Int.natCast_dvd];exact h)
    rw [show normE b (b-a) = (-a*b)*3+(a+b)^2 by unfold normE;ring]
    exact e.pow_left.mul_add_right_left _
  have hd : p=7 → 3 ∣ b-a := by
    intro e
    subst p
    rcases (mod_three_lift (by decide) hc he).2 with h'|h'
    · exact h'
    omega
  obtain ⟨u,v,e,g⟩ := mixed_norm hp he hc hab (by omega) hd (f := 1) (.inl rfl) h3
    (by unfold normE;ring)
  exact ⟨2*u-v,v,.inl ⟨by linarith,by linarith⟩⟩

lemma mixed_free {p : ℕ} (hp : p=5 ∨ p=7) : CubeFree (2*p) := by
  rw [free_iff]
  rcases hp with rfl|rfl <;> decide +kernel

lemma mixed_first {p : ℕ} (hp : p=5 ∨ p=7) : FirstLift (2*p) := by
  intro x y hy he
  obtain ⟨a,b,c,hc,e,hne,hr⟩ := primitive_ratio (mixed_free hp) hy he
  obtain ⟨u,v,h⟩ := mixed_shape hp e hc
  rw [hr]
  exact shape_to_second (u := u) (v := v) hne (by exact_mod_cast h)

theorem ten_fourteen : ¬SumCubes 10 ∧ ¬SumCubes 14 := by
  have aux (p : ℕ) (hp : p=5 ∨ p=7) : ¬SumCubes (2*p) :=
    descent (mixed_free hp) (mixed_first hp) (mixed_second hp) (by omega)
  exact ⟨aux 5 (.inl rfl),aux 7 (.inr rfl)⟩

end CubicTwistsAndSumOfTwoCubes
