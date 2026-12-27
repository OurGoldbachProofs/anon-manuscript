import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbSupport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Enriques
variable {K : Type*} [Field K] [CharZero K]

-- PAIRS
theorem pair01 {x y z l r : K} (n : ¬(x=0 ∧ y=0 ∧ z=0))
    (f : x*y + 5*z^2=0) (g : -x^2 - 2*x*y - 2*y^2 + 5*z^2=0) (h : l ≠ 0)
    (X : l*(y)+r*(-2*x - 2*y)=0) (Y : l*(x)+r*(-2*x - 4*y)=0)
    (Z : l*(10*z)+r*(10*z)=0) : False := by
  by_cases ez : z=0
  · subst z
    have hx : x^3=0 := by linear_combination (-2*x - 2*y)*f + (-x)*g
    have hy : y^3=0 := by linear_combination (-x/2 - y)*f + (-y/2)*g
    exact n ⟨eq_zero_of_pow_eq_zero hx,eq_zero_of_pow_eq_zero hy,rfl⟩
  have p : 20*x + 30*y=0 := by
    apply mul_left_cancel₀ (mul_ne_zero h ez)
    linear_combination (10*z)*X-(-2*x - 2*y)*Z
  have q : 30*x + 40*y=0 := by
    apply mul_left_cancel₀ (mul_ne_zero h ez)
    linear_combination (10*z)*Y-(-2*x - 4*y)*Z
  have hx : x=0 := by linear_combination (-2/5)*p + (3/10)*q
  have hy : y=0 := by linear_combination (3/10)*p + (-1/5)*q
  subst x y
  norm_num [ez] at f

theorem pair02 {x y z l r : K} (n : ¬(x=0 ∧ y=0 ∧ z=0))
    (f : x*y + 5*z^2=0) (g : 12*x^2 + 111*y^2 + 13*z^2=0) (h : l ≠ 0)
    (X : l*(y)+r*(24*x)=0) (Y : l*(x)+r*(222*y)=0)
    (Z : l*(10*z)+r*(26*z)=0) : False := by
  by_cases ez : z=0
  · subst z
    have hx : x^3=0 := by linear_combination (-37*y/4)*f + (x/12)*g
    have hy : y^3=0 := by linear_combination (-4*x/37)*f + (y/111)*g
    exact n ⟨eq_zero_of_pow_eq_zero hx,eq_zero_of_pow_eq_zero hy,rfl⟩
  have p : -240*x + 26*y=0 := by
    apply mul_left_cancel₀ (mul_ne_zero h ez)
    linear_combination (26*z)*X-(24*x)*Z
  have q : 26*x - 2220*y=0 := by
    apply mul_left_cancel₀ (mul_ne_zero h ez)
    linear_combination (26*z)*Y-(222*y)*Z
  have hx : x=0 := by linear_combination (-555/133031)*p + (-13/266062)*q
  have hy : y=0 := by linear_combination (-13/266062)*p + (-60/133031)*q
  subst x y
  norm_num [ez] at f

theorem pair12 {x y z l r : K} (n : ¬(x=0 ∧ y=0 ∧ z=0))
    (f : -x^2 - 2*x*y - 2*y^2 + 5*z^2=0) (g : 12*x^2 + 111*y^2 + 13*z^2=0) (h : l ≠ 0)
    (X : l*(-2*x - 2*y)+r*(24*x)=0) (Y : l*(-2*x - 4*y)+r*(222*y)=0)
    (Z : l*(10*z)+r*(26*z)=0) : False := by
  by_cases ez : z=0
  · subst z
    have hx : x^3=0 := by linear_combination (-1073*x/1433 + 2738*y/1433)*f + (30*x/1433 + 148*y/4299)*g
    have hy : y^3=0 := by linear_combination (32*x/1433 + 116*y/1433)*f + (8*x/4299 + 15*y/1433)*g
    exact n ⟨eq_zero_of_pow_eq_zero hx,eq_zero_of_pow_eq_zero hy,rfl⟩
  have p : -292*x - 52*y=0 := by
    apply mul_left_cancel₀ (mul_ne_zero h ez)
    linear_combination (26*z)*X-(24*x)*Z
  have q : -52*x - 2324*y=0 := by
    apply mul_left_cancel₀ (mul_ne_zero h ez)
    linear_combination (26*z)*Y-(222*y)*Z
  have hx : x=0 := by linear_combination (-581/168976)*p + (13/168976)*q
  have hy : y=0 := by linear_combination (13/168976)*p + (-73/168976)*q
  subst x y
  norm_num [ez] at f

variable {d x y z s t u : K}

theorem noTriple (n : ¬(x=0 ∧ y=0 ∧ z=0)) (e : Equations d x y z s t u)
    (a : s=0) (b : t=0) (c : u=0) : False := by
  subst s t u
  obtain ⟨l,r,v⟩ := e
  norm_num at l r v
  rcases fixedTest (by norm_num) n l.symm r.symm v.symm with ⟨h,_⟩|⟨h,_⟩ <;> norm_num at h

theorem free (n : ¬(x=0 ∧ y=0 ∧ z=0)) (e : Equations d x y z s t u)
    (a : K) (X : a*x=x) (Y : a*y=y) (Z : a*z=z)
    (S : a*s= -s) (T : a*t= -t) (U : a*u= -u) : False := by
  have h : a=1 := by
    by_contra v
    exact n ⟨(mul_eq_zero.mp (show (a-1)*x=0 by linear_combination X)).resolve_left (sub_ne_zero.mpr v),
      (mul_eq_zero.mp (show (a-1)*y=0 by linear_combination Y)).resolve_left (sub_ne_zero.mpr v),
      (mul_eq_zero.mp (show (a-1)*z=0 by linear_combination Z)).resolve_left (sub_ne_zero.mpr v)⟩
  subst a
  exact noTriple n e (by linear_combination S/2) (by linear_combination T/2)
    (by linear_combination U/2)

theorem smooth (hd : d ≠ 0) (n : ¬(x=0 ∧ y=0 ∧ z=0)) (e : Equations d x y z s t u)
    (a b c : K) (S : 2*d*s*a=0) (T : 10*d*t*b=0) (U : 2*d*u*c=0)
    (X : a*y+b*(-2*x-2*y)+c*(24*x)=0) (Y : a*x+b*(-2*x-4*y)+c*(222*y)=0)
    (Z : a*(10*z)+b*(10*z)+c*(26*z)=0) : a=0 ∧ b=0 ∧ c=0 := by
  have f (ha : a ≠ 0) : x*y+5*z^2=0 := by
    have l : s=0 := by simpa [hd,ha] using S
    simpa [l] using e.1.symm
  have g (hb : b ≠ 0) : -x^2-2*x*y-2*y^2+5*z^2=0 := by
    have l : t=0 := by simpa [hd,hb] using T
    have v := e.2.1
    rw [l] at v
    linear_combination -v
  have r (hc : c ≠ 0) : 12*x^2+111*y^2+13*z^2=0 := by
    have l : u=0 := by simpa [hd,hc] using U
    simpa [l] using e.2.2.symm
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> by_cases hc : c=0
  · exact ⟨ha,hb,hc⟩
  · simp [ha,hb,hc] at X Y Z; exact (n ⟨X,Y,Z⟩).elim
  · simp [ha,hb,hc] at X Y Z
    exact (n ⟨by linear_combination -X+Y/2,by linear_combination X/2-Y/2,Z⟩).elim
  · subst a
    exact (pair12 (r:=c) n (g hb) (r hc) hb (by simpa using X) (by simpa using Y) (by simpa using Z)).elim
  · simp [ha,hb,hc] at X Y Z; exact (n ⟨Y,X,Z⟩).elim
  · subst b
    exact (pair02 (r:=c) n (f ha) (r hc) ha (by simpa using X) (by simpa using Y) (by simpa using Z)).elim
  · subst c
    exact (pair01 (r:=b) n (f ha) (g hb) ha (by simpa using X) (by simpa using Y) (by simpa using Z)).elim
  exact (noTriple n e (by simpa [hd,ha] using S) (by simpa [hd,hb] using T)
    (by simpa [hd,hc] using U)).elim
end Enriques
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
