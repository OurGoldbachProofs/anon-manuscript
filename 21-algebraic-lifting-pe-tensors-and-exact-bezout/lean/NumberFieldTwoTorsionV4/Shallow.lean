import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV4.Shallow
variable {K : Type} [Field K]

def minor (x y u v : K) : K := x * v - y * u

theorem relation (a b c d e f g h : K) :
    minor a b c d * minor e f g h - minor a b e f * minor c d g h
      + minor a b g h * minor c d e f = 0 := by
  unfold minor
  ring

/-- Saturation in degree two, over the function field itself. -/
theorem saturate {det l : K} (nz : det ≠ 0) (rel : det * l = 0) : l = 0 :=
  (mul_eq_zero.mp rel).resolve_left nz

theorem fixed_row {x y a b c d : K} (nz : minor a b c d ≠ 0)
    (p : minor x y a b = 0) (q : minor x y c d = 0) : x = 0 ∧ y = 0 := by
  constructor
  · apply saturate nz
    calc
      _ = a * minor x y c d - c * minor x y a b := by unfold minor; ring
      _ = 0 := by rw [p,q]; simp
  · apply saturate nz
    calc
      _ = b * minor x y c d - d * minor x y a b := by unfold minor; ring
      _ = 0 := by rw [p,q]; simp

theorem defects (e b t : Nat) (ram : e = 2 ∨ e = 4)
    (odd : b % 2 = 1) (shallow : b ≤ e) (dual : b + t = 2*e) :
    t > e ∧ ((e = 2 ∧ b = 1 ∧ t = 3) ∨
      (e = 4 ∧ ((b = 1 ∧ t = 7) ∨ (b = 3 ∧ t = 5)))) := by omega

/-- A linear or fixed-row certificate closes the bad-plane argument.
The two hypotheses are the nonvanishing projections on the strict plane. -/
theorem exclude {I : Type} (det : I → K) (x y : K)
    (proj : ∀ i, det i ≠ 0) (row : ¬ (x = 0 ∧ y = 0))
    (cert : (∃ i, det i = 0) ∨
      ∃ a b c d : K, minor a b c d ≠ 0 ∧ minor x y a b = 0 ∧ minor x y c d = 0) :
    False := by
  rcases cert with ⟨i,h⟩ | ⟨a,b,c,d,nz,p,q⟩
  · exact proj i h
  · exact row (fixed_row nz p q)

end NumberFieldTwoTorsionV4.Shallow
