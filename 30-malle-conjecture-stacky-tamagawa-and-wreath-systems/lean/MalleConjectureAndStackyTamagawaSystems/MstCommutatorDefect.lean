import MalleConjectureAndStackyTamagawaSystems.MstBrauerCochain
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {G A : Type*} [Group G] [AddCommGroup A]

theorem defectFormula (c : G → G → A) (b : G → A)
    (h : ∀ x y, c x y = b x + b y - b (x*y)) (x y z : G) (hz : x*y = y*x*z) :
    c x y - c y x - c (y*x) z = -b z := by
  rw [h,h,h,hz]
  abel

theorem unequalDefects {c : G → G → A} {x y u v z : G}
    (h : x*y = y*x*z) (e : u*v = v*u*z)
    (hneq : c x y - c y x - c (y*x) z ≠ c u v - c v u - c (v*u) z) :
    ¬coboundaryOn c Set.univ := by
  rintro ⟨b,hb⟩
  have H : ∀ s t, c s t = b s + b t - b (s*t) :=
    fun s t => hb _ (Set.mem_univ _) _ (Set.mem_univ _)
  exact hneq ((defectFormula c b H x y z h).trans (defectFormula c b H u v z e).symm)

end MalleConjectureAndStackyTamagawaSystems
