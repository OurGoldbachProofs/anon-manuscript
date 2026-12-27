module
public import QuarticAndSexticTwistsMordell.QstInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

def n17 (a b : ℤ) : ℤ := a^2+a*b-4*b^2

lemma split17 (x y : ℤ) (hx : x ≠ 0) (hd : x ∣ y^2+y-4) :
    ∃ a b : ℤ, (n17 a b = x ∨ n17 a b = -x) ∧ x ∣ a - b*y := by
  induction x using (measure Int.natAbs).wf.induction generalizing y with
  | h x ih =>
    by_cases small : |x| ≤ 2
    · rw [abs_le] at small
      rcases (show x = 1 ∨ x = -1 ∨ x = 2 ∨ x = -2 by omega) with h|h|h
      · exact ⟨1,0,by rw [h];decide,by simp [h]⟩
      · exact ⟨1,0,by rw [h];decide,by simp [h]⟩
      · rcases h with rfl|rfl
        · by_cases hy : 2 ∣ y
          · exact ⟨2,1,by decide,by omega⟩
          · exact ⟨-3,1,by decide,by omega⟩
        · by_cases hy : 2 ∣ y
          · exact ⟨2,1,by decide,by simpa using (show (2:ℤ) ∣ 2-y by omega)⟩
          · exact ⟨-3,1,by decide,by simpa using (show (2:ℤ) ∣ -3-y by omega)⟩
    let r := y % x
    have hr : 0 ≤ r := Int.emod_nonneg y hx
    have hr' : r < |x| := Int.emod_lt_abs y hx
    have hey : y = r + x*(y/x) := (Int.emod_add_mul_ediv y x).symm
    have hs : x ∣ r^2+r-4 := by
      obtain ⟨q,hq⟩ := hd
      exact ⟨q - (y/x)*(y+r+1),by linear_combination hq - (y+r+1)*hey⟩
    obtain ⟨s,hs⟩ := hs
    have hne : s ≠ 0 := by
      rintro rfl
      rcases le_or_gt r 1 with h|h <;> nlinarith
    have hlt : Int.natAbs s < Int.natAbs x := by
      have hh : |s| < |x| := by
        apply lt_of_mul_lt_mul_left _ (abs_nonneg x)
        rw [← abs_mul, ← hs, ← sq, abs_lt]
        constructor <;> nlinarith [sq_abs x,sq_nonneg r,show 3 ≤ |x| by omega,
          show r+1 ≤ |x| by omega]
      rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at hh
      exact_mod_cast hh
    obtain ⟨c,d,hc,b,hb⟩ := ih s hlt r hne ⟨x,by rw [hs,mul_comm]⟩
    have hh : c = d*r + s*b := by linarith
    rw [hh] at hc
    let a := r*b + x*d
    have hid : s*n17 a b = x*n17 (d*r+s*b) d := by
      unfold a n17
      linear_combination (s*b^2-x*d^2)*hs
    refine ⟨a,b,?_,d-b*(y/x),?_⟩
    · rcases hc with hc|hc
      · exact Or.inl (mul_left_cancel₀ hne (by rw [hid,hc,mul_comm]))
      · exact Or.inr (mul_left_cancel₀ hne (by rw [hid,hc]; ring))
    · unfold a
      linear_combination -b*hey

def u17 (a b : ℤ) : ℤ := a^3+12*a*b^2+4*b^3
def v17 (a b : ℤ) : ℤ := 3*a^2*b+3*a*b^2+5*b^3
def re17 (q t a b : ℤ) : ℤ := q*u17 a b+4*t*v17 a b
def im17 (q t a b : ℤ) : ℤ := (q+t)*v17 a b+t*u17 a b

lemma n17cube (q t a b : ℤ) : n17 (re17 q t a b) (im17 q t a b) = n17 q t*(n17 a b)^3 := by
  unfold n17 re17 im17 u17 v17
  ring

lemma n17choose {x Y Z : ℤ} (hx : x ≠ 0) (he : n17 Y Z = x^3) (ho : IsCoprime x Z) :
    ∃ a b : ℤ, (n17 a b = x ∨ n17 a b = -x) ∧ x ∣ a*Z-b*Y := by
  obtain ⟨m,n,h⟩ := ho
  let r := n*Y
  have hh : Z*r = Y - x*(m*Y) := by unfold r; linear_combination Y*h
  have hd : x ∣ r^2 + r - 4 := by
    apply (show IsCoprime x (Z^2) from (show IsCoprime x Z from ⟨m,n,h⟩).pow_right).dvd_of_dvd_mul_left
    refine ⟨x^2 - (Z*r+Y+Z)*m*Y,?_⟩
    unfold n17 at he
    linear_combination (Z*r+Y+Z)*hh + he
  obtain ⟨a,b,hn,d,hd'⟩ := split17 x r hx hd
  exact ⟨a,b,hn,d*Z-b*m*Y,by linear_combination Z*hd' + b*hh⟩

lemma n17factor {x Y Z : ℤ} (hx : x ≠ 0) (he : n17 Y Z = x^3) (ho : IsCoprime x Z) :
    ∃ q t a b : ℤ, (n17 q t = 1 ∨ n17 q t = -1) ∧
      Y = re17 q t a b ∧ Z = im17 q t a b := by
  obtain ⟨a,b,hn,d,hd⟩ := n17choose hx he ho
  let u := u17 a b
  let v := v17 a b
  have h₀ : n17 u v = (n17 a b)^3 := by unfold u v u17 v17 n17; ring
  have ht : x^3 ∣ Z*u-Y*v := by
    apply (show IsCoprime (x^3) (Z^2) from ho.pow_left.pow_right).dvd_of_dvd_mul_left
    refine ⟨d^3 - b^2*(-Y*b+3*Z*a+Z*b),?_⟩
    have hh := congrArg (fun i : ℤ => i^3) hd
    unfold u v u17 v17
    unfold n17 at he
    linear_combination hh - b^2*(-Y*b+3*Z*a+Z*b)*he
  obtain ⟨t,ht⟩ := ht
  have hq : x^3 ∣ Y*(u+v)-4*Z*v := by
    apply (show IsCoprime (x^3) Z from ho.pow_left).dvd_of_dvd_mul_left
    unfold n17 at he
    exact ⟨Y*t+v,by linear_combination Y*ht + v*he⟩
  obtain ⟨q,hq⟩ := hq
  have hne := pow_ne_zero 3 hx
  have hq' : x^3*n17 q t = n17 u v := by
    apply mul_left_cancel₀ hne
    unfold n17 at he ⊢
    linear_combination -(Y*(u+v)-4*Z*v+x^3*q+x^3*t)*hq -
      (Y*(u+v)-4*Z*v-4*(Z*u-Y*v+x^3*t))*ht + (u^2+u*v-4*v^2)*he
  have hr : x^3*re17 q t a b = Y*n17 u v := by
    change x^3*(q*u+4*t*v) = _
    unfold n17
    linear_combination -u*hq - 4*v*ht
  have hi : x^3*im17 q t a b = Z*n17 u v := by
    change x^3*((q+t)*v+t*u) = _
    unfold n17
    linear_combination -v*hq - (v+u)*ht
  rcases hn with hn|hn
  · rw [h₀,hn] at hq' hr hi
    exact ⟨q,t,a,b,Or.inl (mul_left_cancel₀ hne (by linear_combination hq')),
      mul_left_cancel₀ hne (by linear_combination -hr),
      mul_left_cancel₀ hne (by linear_combination -hi)⟩
  · rw [h₀,hn] at hq' hr hi
    refine ⟨-q,-t,a,b,Or.inr (mul_left_cancel₀ hne ?_),mul_left_cancel₀ hne ?_,
      mul_left_cancel₀ hne ?_⟩
    · unfold n17 at hq' ⊢;linear_combination hq'
    · unfold re17 at hr ⊢;linear_combination hr
    · unfold im17 at hi ⊢;linear_combination hi

end QuarticAndSexticTwistsMordell
