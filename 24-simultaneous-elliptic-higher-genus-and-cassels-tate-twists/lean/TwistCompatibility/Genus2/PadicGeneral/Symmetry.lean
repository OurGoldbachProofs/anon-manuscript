import TwistCompatibility.Genus2.PadicGeneral.Centered

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral
open Elliptic.Odd
open scoped Classical
local notation "𝔽" => ZMod 2
local notation "SC" => Elliptic.Odd.Class
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y : ℚ_[p]} {z : Fin 5 → SC}
open Family (V Fiber)
open Local.Orbit (Mat J J_sq)
open Matrix hiding J
open Family.PadicH (s total row)
variable {h : ℚ_[p]}

def pattern {A : Type} [AddCommGroup A] (e q a b c : A) : Fin 5 → Fin 5 → A :=
  ![![0,e+a,e+q,e+b,e+(c+q)],
    ![a,0,e,e+c,e+b],
    ![q,0,0,e,e+q],
    ![b,c,0,0,e+a],
    ![c+q,b,q,a,0]]

theorem centered_classes (H : Separated h) (i j : Fin 5) :
    cl (centered h i - centered h j) =
    pattern (cl (-1 : ℚ_[p])) (cl h) (cl (h-1)) (cl (h+1)) (cl (2 : ℚ_[p])) i j := by
  have h2 : (2 : ℚ_[p]) ≠ 0 := by norm_num
  have ha := sub_ne_zero.mpr H.right
  have hb : h + 1 ≠ 0 := by simpa only [sub_neg_eq_add] using sub_ne_zero.mpr H.left
  have hc := mul_ne_zero h2 H.nz
  have ho : cl (1 : ℚ_[p]) = 0 := cl_square one_ne_zero IsSquare.one
  have hm : cl (2*h) = cl (2 : ℚ_[p]) + cl h := cl_mul h2 H.nz
  fin_cases i <;> fin_cases j
  · exact (congrArg cl (sub_self (-h : ℚ_[p]))).trans (cl_zero p)
  · exact (congrArg cl (show (-h : ℚ_[p]) - (-1) = -(h-1) by ring)).trans (cl_neg ha)
  · exact (congrArg cl (show (-h : ℚ_[p]) - (0) = -(h) by ring)).trans (cl_neg H.nz)
  · exact (congrArg cl (show (-h : ℚ_[p]) - (1) = -(h+1) by ring)).trans (cl_neg hb)
  · exact ((congrArg cl (show (-h : ℚ_[p]) - (h) = -(2*h) by ring)).trans (cl_neg hc)).trans (congrArg (cl (-1 : ℚ_[p]) + ·) hm)
  · exact congrArg cl (show (-1 : ℚ_[p]) - (-h) = (h-1) by ring)
  · exact (congrArg cl (sub_self (-1 : ℚ_[p]))).trans (cl_zero p)
  · exact congrArg cl (show (-1 : ℚ_[p]) - (0) = -(1) by ring)
  · exact (congrArg cl (show (-1 : ℚ_[p]) - (1) = -(2) by ring)).trans (cl_neg h2)
  · exact (congrArg cl (show (-1 : ℚ_[p]) - (h) = -(h+1) by ring)).trans (cl_neg hb)
  · exact congrArg cl (show (0 : ℚ_[p]) - (-h) = (h) by ring)
  · exact (congrArg cl (show (0 : ℚ_[p]) - (-1) = (1) by ring)).trans ho
  · exact (congrArg cl (sub_self (0 : ℚ_[p]))).trans (cl_zero p)
  · exact congrArg cl (show (0 : ℚ_[p]) - (1) = -(1) by ring)
  · exact (congrArg cl (show (0 : ℚ_[p]) - (h) = -(h) by ring)).trans (cl_neg H.nz)
  · exact congrArg cl (show (1 : ℚ_[p]) - (-h) = (h+1) by ring)
  · exact congrArg cl (show (1 : ℚ_[p]) - (-1) = (2) by ring)
  · exact (congrArg cl (show (1 : ℚ_[p]) - (0) = (1) by ring)).trans ho
  · exact (congrArg cl (sub_self (1 : ℚ_[p]))).trans (cl_zero p)
  · exact (congrArg cl (show (1 : ℚ_[p]) - (h) = -(h-1) by ring)).trans (cl_neg ha)
  · exact (congrArg cl (show (h : ℚ_[p]) - (-h) = (2*h) by ring)).trans hm
  · exact congrArg cl (show (h : ℚ_[p]) - (-1) = (h+1) by ring)
  · exact congrArg cl (show (h : ℚ_[p]) - (0) = (h) by ring)
  · exact congrArg cl (show (h : ℚ_[p]) - (1) = (h-1) by ring)
  · exact (congrArg cl (sub_self (h : ℚ_[p]))).trans (cl_zero p)

theorem centered_depths (hp : p ≠ 2) (H : Separated h) (hu : (cl h).1 = 0) :
    depths (centered h) = pattern 0 0 (cl (h-1)).1 (cl (h+1)).1 0 := by
  funext i j
  rw [depths,centered_classes H]
  fin_cases i <;> fin_cases j <;>
    simp [pattern,hu,parity_zero (Family.PadicH.two_norm hp),mn]

theorem centered_signs (H : Separated h) (hs : IsSquare h) :
    signs (centered h) = pattern (bit (-1 : ZMod p)) 0 (cl (h-1)).2 (cl (h+1)).2 (cl (2 : ℚ_[p])).2 := by
  funext i j
  rw [signs,centered_classes H,cl_square H.nz hs]
  fin_cases i <;> fin_cases j <;> simp [pattern,mn]

theorem mutually_exclusive (hp : p ≠ 2) (hu : (cl h).1 = 0) :
    (cl (h-1)).1 = 0 ∨ (cl (h+1)).1 = 0 := by
  by_cases hh : 1 < ‖h‖
  · left
    rwa [dominates hp (by rwa [NormOneClass.norm_one] : ‖(1 : ℚ_[p])‖ < ‖h‖)]
  by_cases ht : ‖h-1‖ = 1
  · exact Or.inl (parity_zero ht)
  have he : ‖h-1‖ < 1 := lt_of_le_of_ne ((Elliptic.Odd.norm_sub_le h 1).trans
    (by simp [not_lt.mp hh])) ht
  right
  exact parity_zero (Family.PadicH.near_norm (Family.PadicH.two_norm hp)
    (by rwa [show h+1-2 = h-1 by ring]))

end TwistCompatibility.Genus2.PadicGeneral
