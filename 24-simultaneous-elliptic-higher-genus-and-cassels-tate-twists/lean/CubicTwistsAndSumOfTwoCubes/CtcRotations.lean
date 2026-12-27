module
public import CubicTwistsAndSumOfTwoCubes.CtcCubeClasses
public import CubicTwistsAndSumOfTwoCubes.CtcValuation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

def RationalLevel (n : ℕ) (r : ℚ) : Prop :=
  ∃ X : ℚ, X^3 = 432*n^2*(1+3*r^2)

def DualLevel (n : ℕ) (s : ℚ) : Prop :=
  ∃ w : ℚ, 16*n^2*(s^2-1) = w^3

lemma second_norm {s : ℚ} (hs : s^2 ≠ 1) :
    1 + 3*(second s)^2 = (s^2+3)^3 / (27*(s^2-1)^2) := by
  have hd := sub_ne_zero.mpr hs
  rw [second]
  generalize e : s^2-1 = a at hd ⊢
  field_simp
  grind +ring

lemma first_norm (r : ℚ) :
    (first r)^2-1 = (r^2-1)^3/(1+3*r^2)^2 := by
  rw [first,add_comm (3*r^2) 1]
  field_simp
  ring

lemma dual_level {s : ℚ} {n : ℕ} (hs : s^2 ≠ 1) (h : RationalLevel n (second s)) :
    DualLevel n s := by
  obtain ⟨X,hX⟩ := h
  have hd := sub_ne_zero.mpr hs
  refine ⟨X*(s^2-1)/(s^2+3),?_⟩
  rw [div_pow,mul_pow,hX,second_norm hs]
  generalize e : s^2-1 = a at hd ⊢
  field_simp
  ring

lemma rational_level {r : ℚ} {n : ℕ} (hr : r^2 ≠ 1) (h : DualLevel n (first r)) :
    RationalLevel n r := by
  obtain ⟨w,he⟩ := h
  have hd := sub_ne_zero.mpr hr
  refine ⟨3*w*(1+3*r^2)/(r^2-1),?_⟩
  rw [div_pow,mul_pow,mul_pow,← he,first_norm]
  generalize e : r^2-1 = a at hd ⊢
  field_simp
  ring

lemma dual_cases {s : ℚ} {n p : ℕ} (hs : single p n)
    (he : s^2 ≠ 1) (h : DualLevel n s) :
    (∃ z : ℚ, (s-1)/(s+1)=z^3) ∨ (∃ z : ℚ, -2/(s-1)=z^3) ∨ (∃ z : ℚ, (s+1)/2=z^3) := by
  have hn := (single_free hs).1
  have hp : s+1 ≠ 0 := by intro e; apply he; rw [show s = -1 by linarith]; norm_num
  have hm : s-1 ≠ 0 := by intro e; apply he; rw [show s = 1 by linarith]; norm_num
  obtain ⟨w,hw⟩ := h
  let d := (n:ℚ)*(s-1)/2
  let e := (n:ℚ)*(s+1)/2
  have hd : d ≠ 0 := by unfold d; positivity
  have he' : e ≠ 0 := by unfold e; positivity
  have hde : e-d = n := by unfold d e; ring
  have hw' : e*d = (w/4)^3 := by unfold d e; linarith
  have h' := choose_rotation hs hd he' hde ⟨_,hw'⟩
  rwa [show d/e = (s-1)/(s+1) by unfold d e; field_simp,
    show -(n:ℚ)/d = -2/(s-1) by unfold d; field_simp,
    show e/n = (s+1)/2 by unfold e; field_simp] at h'

lemma rotate {s : ℚ} {n : ℕ} (casesIn :
    (∃ z : ℚ, (s-1)/(s+1)=z^3) ∨ (∃ z : ℚ, -2/(s-1)=z^3) ∨ (∃ z : ℚ, (s+1)/2=z^3))
    (he : s^2 ≠ 1) (h : DualLevel n s) :
    ∃ t : ℚ, t^2 ≠ 1 ∧ DualLevel n t ∧ second t = second s ∧ ∃ z : ℚ, (t-1)/(t+1)=z^3 := by
  have hp : s+1 ≠ 0 := by intro e; apply he; rw [show s = -1 by linarith]; norm_num
  have hm : s-1 ≠ 0 := by intro e; apply he; rw [show s = 1 by linarith]; norm_num
  have hd := sub_ne_zero.mpr he
  obtain ⟨w,hw⟩ := h
  rcases casesIn with e|⟨z,e⟩|⟨z,e⟩
  · exact ⟨s,he,⟨w,hw⟩,rfl,e⟩
  · let t := (s-3)/(s+1)
    have h1 : t+1 = 2*(s-1)/(s+1) := by unfold t; field_simp; ring
    have h2 : t^2-1 = -8*(s-1)/(s+1)^2 := by unfold t; field_simp; ring
    have ht : t^2-1 ≠ 0 := by rw [h2]; positivity
    refine ⟨t,sub_ne_zero.mp ht,⟨-2*w/(s+1),?_⟩,?_,z,?_⟩
    · rw [h2,div_pow,mul_pow,← hw]
      field_simp
      ring
    · rw [second,second,div_eq_div_iff (mul_ne_zero (by decide) ht) (mul_ne_zero (by decide) hd)]
      unfold t
      field_simp
      ring
    · rw [h1,← e]
      unfold t
      field_simp
      ring
  · let t := -(s+3)/(s-1)
    have h1 : t+1 = -4/(s-1) := by unfold t; field_simp; ring
    have h2 : t^2-1 = 8*(s+1)/(s-1)^2 := by unfold t; field_simp; ring
    have ht : t^2-1 ≠ 0 := by rw [h2]; positivity
    refine ⟨t,sub_ne_zero.mp ht,⟨2*w/(s-1),?_⟩,?_,z,?_⟩
    · rw [h2,div_pow,mul_pow,← hw]
      field_simp
      ring
    · rw [second,second,div_eq_div_iff (mul_ne_zero (by decide) ht) (mul_ne_zero (by decide) hd)]
      unfold t
      field_simp
      ring
    · rw [h1,← e]
      unfold t
      field_simp
      ring

lemma first_inverse {t z : ℚ} (ht : t^2 ≠ 1) (hz : (t-1)/(t+1) = z^3) :
    ∃ r : ℚ, first r = t := by
  have hp : t+1 ≠ 0 := by intro e; apply ht; rw [show t = -1 by linarith]; norm_num
  field_simp at hz
  have hd : 1-z ≠ 0 := by intro e; rw [show z=1 by linarith] at hz; linarith
  refine ⟨(1+z)/(1-z),?_⟩
  unfold first
  rw [div_eq_iff (by positivity)]
  field_simp
  linarith

theorem inverse_triple {s : ℚ} {n p : ℕ} (hs : single p n) (he : s^2 ≠ 1)
    (h : RationalLevel n (second s)) :
    ∃ r : ℚ, RationalLevel n r ∧ r^2 ≠ 1 ∧ second (first r) = second s := by
  obtain ⟨t,ht,hl,eq,z,hz⟩ := rotate (dual_cases hs he (dual_level he h)) he (dual_level he h)
  obtain ⟨r,rfl⟩ := first_inverse ht hz
  have hr : r^2 ≠ 1 := by
    intro h1
    apply ht
    apply sub_eq_zero.mp
    rw [first_norm,h1]
    norm_num
  exact ⟨r,rational_level hr hl,hr,eq⟩

end CubicTwistsAndSumOfTwoCubes
