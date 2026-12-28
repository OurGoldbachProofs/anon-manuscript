import SolvableDescentAndGrunwaldSystems.SdgDefect

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {G A : Type*} [Group G] [AddCommGroup A]

def changeSection (c : G → G → A) (u : G → A) (x y : G) :=
  c x y + u x + u y - u (x*y)

theorem change_cocycle (c : G → G → A) (hc : cocycle c) (u : G → A) (hu : u 1 = 0) :
    cocycle (changeSection c u) := by
  refine ⟨fun x => by simp [changeSection,hc.1,hu], fun x => by
    simp [changeSection,hc.2.1,hu],?_⟩
  intro x y z
  unfold changeSection
  rw [mul_assoc]
  calc
    _ = c x y + c (x*y) z + (u x + u y + u z - u (x*(y*z))) := by abel
    _ = _ := by rw [hc.2.2]; abel

theorem change_cancel (c : G → G → A) (u : G → A) :
    changeSection (changeSection c u) (fun x => -u x) = c := by
  funext x y
  simp only [changeSection, sub_neg_eq_add]
  abel

end SolvableDescentAndGrunwaldSystems
