module
public import QuarticAndSexticTwistsMordell.QstSexticPoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

def binaryDisc (a b c d : ℤ) : ℤ :=
  a^2*d^2 - 6*a*b*c*d + 4*a*c^3 + 4*b^3*d - 3*b^2*c^2

def coverForm (x y : ℤ) : ℤ := 9*x^3 - 18*x^2*y - 18*x*y^2 - 10*y^3

def coverH (x y : ℤ) : ℤ := 90*x^2 + 126*x*y - 24*y^2

def coverG (x y : ℤ) : ℤ :=
  (9*x^2-12*x*y-6*y^2)*(63*x-24*y) - (-6*x^2-12*x*y-10*y^2)*(90*x+63*y)

theorem cover_discriminant : binaryDisc 9 (-6) (-6) (-10) = 4 * (-27 * (-227)) := by
  decide

theorem cover_syzygy (x y : ℤ) :
    coverG x y ^ 2 = coverH x y ^ 3 + 6129 * coverForm x y ^ 2 := by
  unfold coverG coverH coverForm
  ring

theorem cover_mod_seven (x y : ℤ) (h : coverForm x y = 0) : 7 ∣ x ∧ 7 ∣ y := by
  have hz : ∀ a b : ZMod 7,
      9*a^3-18*a^2*b-18*a*b^2-10*b^3 = 0 → a = 0 ∧ b = 0 := by decide +kernel
  unfold coverForm at h
  have he := congrArg (Int.cast : ℤ → ZMod 7) h
  push_cast at he
  obtain ⟨ha,hb⟩ := hz x y he
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 7).mp ha,
         (ZMod.intCast_zmod_eq_zero_iff_dvd y 7).mp hb⟩

theorem cover_irreducible (x y : ℤ) (h : coverForm x y = 0) : x = 0 ∧ y = 0 := by
  by_cases he : x = 0 ∧ y = 0
  · exact he
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := cover_mod_seven x y h
  have h' : coverForm a b = 0 := by
    rw [ha,hb] at h
    unfold coverForm at *
    apply mul_left_cancel₀ (show (343 : ℤ) ≠ 0 by decide)
    linear_combination h
  obtain ⟨h₁,h₂⟩ := cover_irreducible a b h'
  simp [ha,hb,h₁,h₂]
termination_by x.natAbs + y.natAbs
decreasing_by
  rw [ha,hb,Int.natAbs_mul,Int.natAbs_mul]
  change _ < 7 * a.natAbs + 7 * b.natAbs
  omega

/-- Unit cube tests at 2 and 227, and the stronger Hensel test at 3.
At 3 the chosen z is 1, hence the derivative has valuation one. -/
theorem cover_bad_places :
    coverForm 1 0 % 2 = 1 ∧ coverForm 0 156 % 227 = 1 ∧
    coverForm 0 2 % 27 = 1 ∧ Nat.Prime 227 := by decide +kernel

theorem cover_point {x y z : ℤ} (hc : coverForm x y = z^3)
    (hn : x ≠ 0 ∨ y ≠ 0) :
    ∃ P : (sCurve 6129).Point, P ≠ 0 := by
  have hz : z ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide)] at hc
    obtain ⟨hx,hy⟩ := cover_irreducible x y hc
    exact hn.elim (fun h => h hx) (fun h => h hy)
  have he := cover_syzygy x y
  rw [hc] at he
  have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast hz
  have h : ((coverG x y : ℚ) / z^3)^2 = ((coverH x y : ℚ) / z^2)^3 + ((6129 : ℤ) : ℚ) := by
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
    norm_num
    field_simp
    have e := congrArg (Int.cast : ℤ → ℚ) he
    push_cast at e
    linear_combination e
  exact ⟨_, WeierstrassCurve.Affine.Point.some_ne_zero (sNonsingular (by decide) h)⟩

end QuarticAndSexticTwistsMordell
