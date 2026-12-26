import TwistCompatibility.Elliptic.Padic.Kummer

noncomputable section
namespace TwistCompatibility.Elliptic.Odd

open Mixed.Isogeny
open scoped Classical

local notation "𝔽" => ZMod 2
variable {p : ℕ} [Fact p.Prime]

variable {h k x u y v : ℚ_[p]} {a b c f g j : Class}

theorem cancel_pair (a b : Class) : a + b + a = b := by
  rw [add_right_comm,twice,zero_add]

theorem root_product (s : Distinct h k) :
    cl (-h) + cl (-k) = cl (h*k) := by
  rw [← cl_mul (neg_ne_zero.mpr s.left) (neg_ne_zero.mpr s.right),neg_mul_neg]

/-- Evaluate the secant identity at the branch point, using the linear coefficient
when one input is the branch point itself. -/
theorem secant_slot (s : Distinct h k) {m r z : ℚ_[p]} (hx : x ≠ u)
    (e : On h k x (m*x+r)) (d : On h k u (m*u+r))
    (hz : z = h+k+m^2-x-u) (nz : z ≠ 0) :
    (if x = 0 then cl (-h) + cl (-k) else cl x) +
      (if u = 0 then cl (-h) + cl (-k) else cl u) = cl z := by
  unfold On at e d
  have he : x*u*z = r^2 := by
    rw [hz]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
    linear_combination u*e - x*d
  have hd : x*u+x*z+u*z = h*k-2*m*r := by
    rw [hz]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
    linear_combination e-d
  by_cases x0 : x = 0
  · subst x
    have u0 := Ne.symm hx
    have r0 : r = 0 := by simpa using e
    have t : u*z = h*k := by simpa [r0] using hd
    rw [ite_eq_left rfl,ite_eq_right u0,root_product s,← t,cl_mul u0 nz,cancel_pair]
  by_cases u0 : u = 0
  · subst u
    have r0 : r = 0 := by simpa using d
    have t : x*z = h*k := by simpa [r0] using hd
    rw [ite_eq_right x0,ite_eq_left rfl,root_product s,← t,cl_mul x0 nz,← add_assoc,twice,zero_add]
  have he' := cl_square (mul_ne_zero (mul_ne_zero x0 u0) nz)
    ((isSquare_iff_exists_sq _).mpr ⟨r,he⟩)
  rw [cl_mul (mul_ne_zero x0 u0) nz,cl_mul x0 u0] at he'
  rw [ite_eq_right x0,ite_eq_right u0]
  exact add_right_cancel (he'.trans (twice (cl z)).symm)

theorem secant (hp : p ≠ 2) (s : Distinct h k) (hm : At h k x a b c) (hn : At h k u f g j)
    (hx : x ≠ u) : Hit h k (a+f) (b+g) (c+j) := by
  obtain ⟨ex,y,hy⟩ := (at_iff hp s).mp hm
  obtain ⟨eu,v,hv⟩ := (at_iff hp s).mp hn
  let m := (y-v)/(x-u)
  let r := y-m*x
  let z := h+k+m^2-x-u
  have yx : m*x+r = y := by unfold r; ring
  have vu : m*u+r = v := by
    unfold r m
    field_simp [sub_ne_zero.mpr hx]
    ring
  have e : On h k x (m*x+r) := yx ▸ hy
  have d : On h k u (m*u+r) := vu ▸ hv
  simp only [coords,Prod.mk.injEq] at ex eu
  refine Or.inr ⟨z,?_,?_,?_,?_⟩
  · calc
      _ = (a+b+c)+(f+g+j) := by abel
      _ = _ := by rw [hm.1,hn.1,add_zero]
  · intro nz
    rw [← ex.1,← eu.1]
    exact secant_slot s hx e d rfl nz
  · intro nz
    have hs : Distinct (-h) (k-h) := ⟨neg_ne_zero.mpr s.left,sub_ne_zero.mpr s.apart.symm,
      fun he => s.right (by linear_combination -he)⟩
    have tr (t : ℚ_[p]) (ht : On h k t (m*t+r)) :
        On (-h) (k-h) (t-h) (m*(t-h)+(m*h+r)) := by
      unfold On at ht ⊢
      linear_combination ht
    have hh := secant_slot hs (fun hxu => hx (sub_left_inj.mp hxu)) (tr x e) (tr u d)
      (z := z-h) (by unfold z; ring) (sub_ne_zero.mpr nz)
    rw [← ex.2.1,← eu.2.1]
    simpa only [sub_eq_zero,neg_neg,neg_sub] using hh
  · intro nz
    have hs : Distinct (-k) (h-k) := ⟨neg_ne_zero.mpr s.right,sub_ne_zero.mpr s.apart,
      fun he => s.left (by linear_combination -he)⟩
    have tr (t : ℚ_[p]) (ht : On h k t (m*t+r)) :
        On (-k) (h-k) (t-k) (m*(t-k)+(m*k+r)) := by
      unfold On at ht ⊢
      linear_combination ht
    have hh := secant_slot hs (fun hxu => hx (sub_left_inj.mp hxu)) (tr x e) (tr u d)
      (z := z-k) (by unfold z; ring) (sub_ne_zero.mpr nz)
    rw [← ex.2.2,← eu.2.2]
    simpa only [sub_eq_zero,neg_neg,neg_sub] using hh

theorem add_hit (hp : p ≠ 2) (s : Distinct h k) (m : Hit h k a b c) (n : Hit h k f g j) :
    Hit h k (a+f) (b+g) (c+j) := by
  rcases m with ⟨rfl,rfl,rfl⟩|⟨x,m⟩
  · simpa using n
  rcases n with ⟨rfl,rfl,rfl⟩|⟨u,n⟩
  · rw [add_zero,add_zero,add_zero]
    exact Or.inr ⟨x,m⟩
  by_cases hn : x = u
  · subst u
    have he := at_unique hp s m n
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    rw [twice,twice,twice]
    exact zero_hit _ _
  exact secant hp s m n hn

end TwistCompatibility.Elliptic.Odd
