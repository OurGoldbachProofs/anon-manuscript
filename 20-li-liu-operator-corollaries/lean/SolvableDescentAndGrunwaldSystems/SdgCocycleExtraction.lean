import SolvableDescentAndGrunwaldSystems.SdgDefect

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! Recover the factor-set law directly from a section with central errors. -/
variable {G H A : Type*} [Group G] [Group H] [AddCommGroup A]

theorem section_cocycle (s : G → H) (e : A → H) (c : G → G → A)
    (hi : Function.Injective e) (he : ∀ a b, e (a+b) = e a * e b) (hz : e 0 = 1)
    (hc : ∀ x a, s x * e a = e a * s x) (hs : s 1 = 1)
    (hd : ∀ x y, s x * s y = e (c x y) * s (x*y)) : cocycle c := by
  refine ⟨fun x => hi (mul_right_cancel (b := s x) ?_),fun x =>
    hi (mul_right_cancel (b := s x) ?_),?_⟩
  · simpa [hs,hz] using (hd 1 x).symm
  · simpa [hs,hz] using (hd x 1).symm
  intro x y z
  apply hi
  apply mul_right_cancel (b := s (x*y*z))
  rw [he,he,mul_assoc (e (c x y)),← hd,← mul_assoc,← hd,mul_assoc,hd y z,← mul_assoc,
    hc,mul_assoc,hd x (y*z),mul_assoc x, mul_assoc]

end SolvableDescentAndGrunwaldSystems
