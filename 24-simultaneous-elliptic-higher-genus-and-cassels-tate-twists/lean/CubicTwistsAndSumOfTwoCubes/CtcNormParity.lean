module
public import CubicTwistsAndSumOfTwoCubes.CtcFirstDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

def normE (a b : ℤ) := a^2-a*b+b^2
def cubeE (A B : ℤ) :=
  ∃ u v : ℤ, A=u^3-3*u*v^2+v^3 ∧ B=3*u*v*(u-v)

lemma preserve_primitive {x y a b : ℤ} (h : IsCoprime x y) (i j k l : ℤ)
    (hx : x = i*a+j*b) (hy : y=k*a+l*b) : IsCoprime a b := by
  obtain ⟨u,v,h⟩ := h
  rw [hx,hy] at h
  exact ⟨u*i+v*k,u*j+v*l,by linarith⟩

lemma splitE {A B m c : ℤ} (h : IsCoprime A B) (hb : 3 ∣ B)
    (hc : IsCoprime (normE A B) 3) (hm : IsCoprime (normE A B) m)
    (he : normE A B*m=c^3) : cubeE A B := by
  let K := CyclotomicField 3 ℚ
  let : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
  let : NumberField K := IsCyclotomicExtension.numberField {3} ℚ _
  exact eisenstein_split (IsCyclotomicExtension.zeta_spec 3 ℚ K) h hb hc ⟨m,c,hm,he⟩

lemma cube_even {A B : ℤ} (h : cubeE A B) : 2 ∣ B := by
  obtain ⟨u,v,_,rfl⟩ := h
  rcases Int.even_or_odd u with ⟨k,h⟩|⟨k,h⟩
  · exact ⟨3*k*v*(u-v),by rw [h];ring⟩
  rcases Int.even_or_odd v with ⟨l,g⟩|⟨l,g⟩
  · exact ⟨3*u*l*(u-v),by rw [g];ring⟩
  exact ⟨3*u*v*(k-l),by rw [h,g];ring⟩

lemma odd_real {A B : ℤ} (h : IsCoprime A B) (hb : 2 ∣ B) : ¬ 2 ∣ A :=
  fun ha => (by decide : ¬IsUnit (2:ℤ)) (h.isUnit_of_dvd' ha hb)

lemma real_split {A B m c : ℤ} (h : IsCoprime A B) (hb : 2 ∣ B)
    (hc : IsCoprime (normE A B) 3) (hm : IsCoprime (normE A B) m)
    (he : normE A B*m=c^3) : cubeE A B := by
  by_cases hd : 3 ∣ B
  · exact splitE h hd hc hm he
  have hA := odd_real h hb
  have h3 : ¬ 3 ∣ normE A B := fun ht =>
    (by decide : ¬IsUnit (3:ℤ)) (hc.symm.isUnit_of_dvd ht)
  have hcase : 3 ∣ A ∨ 3 ∣ A-B := by
    have aux : ∀ i j : ZMod 3, j ≠ 0 → i^2-i*j+j^2 ≠ 0 → i=0 ∨ i-j=0 := by decide
    change ((3:ℕ):ℤ) ∣ A ∨ ((3:ℕ):ℤ) ∣ A-B
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd A 3,← ZMod.intCast_zmod_eq_zero_iff_dvd (A-B) 3,
      Int.cast_sub]
    have ne : ((normE A B:ℤ):ZMod 3) ≠ 0 :=
      mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h3
    unfold normE at ne
    push_cast at ne
    exact aux _ _ (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd) ne
  exfalso
  rcases hcase with h'|h'
  · have hz : normE (B-A) (-A) = normE A B := by unfold normE;ring
    have hcp := preserve_primitive (a := B-A) (b := -A) h 0 (-1) 1 (-1) (by ring) (by ring)
    have he' := cube_even (splitE hcp (dvd_neg.mpr h') (by rwa [hz]) (m := m)
      (by rwa [hz]) (c := c) (by rwa [hz]))
    omega
  · have hz : normE (-B) (A-B) = normE A B := by unfold normE;ring
    have hcp := preserve_primitive (a := -B) (b := A-B) h (-1) 1 (-1) 0 (by ring) (by ring)
    have he' := cube_even (splitE hcp h' (by rwa [hz]) (m := m)
      (by rwa [hz]) (c := c) (by rwa [hz]))
    omega

lemma seven_split {A B : ℤ} (hd : 7 ∣ normE A B) :
    ∃ x y : ℤ, (A=x-3*y ∧ B=3*x-2*y) ∨ (A= -2*x+3*y ∧ B= -3*x+y) := by
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (normE A B) 7).mpr hd
  unfold normE at hh
  push_cast at hh
  have aux : ∀ i j : ZMod 7, i^2-i*j+j^2=0 → j=3*i ∨ i=3*j := by decide
  rcases aux _ _ hh with h|h
  · have : (7:ℤ) ∣ B-3*A := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
      (by push_cast; rw [h,sub_self])
    obtain ⟨k,hk⟩ := this
    exact ⟨A+3*k,k,.inl ⟨by ring,by linarith⟩⟩
  · have : (7:ℤ) ∣ A-3*B := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
      (by push_cast; rw [h,sub_self])
    obtain ⟨k,hk⟩ := this
    exact ⟨k,B+3*k,.inr ⟨by linarith,by ring⟩⟩

lemma seven_block {A B m c : ℤ} (h : IsCoprime A B) (hb : 2 ∣ B) (h₃ : 3 ∣ B)
    (hc : IsCoprime (normE A B) 3) (hm : IsCoprime (normE A B) m)
    (hd : 7 ∣ normE A B) (he : normE A B*m=7*c^3) : False := by
  have hA := odd_real h hb
  obtain ⟨x,y,hxy⟩ := seven_split hd
  have eq : normE A B = 7*normE x y := by
    rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold normE <;> ring
  have hcp : IsCoprime x y := by
    rcases hxy with ⟨e,f⟩|⟨e,f⟩
    · exact preserve_primitive h 1 (-3) 3 (-2) (by linarith) (by linarith)
    · exact preserve_primitive h (-2) 3 (-3) 1 (by linarith) (by linarith)
  rw [eq] at hc hm he
  have e := cube_even (splitE hcp (by omega) hc.of_mul_left_right hm.of_mul_left_right
    (c := c) (by linarith))
  omega

end CubicTwistsAndSumOfTwoCubes
