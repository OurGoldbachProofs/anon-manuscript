import SolvableDescentAndGrunwaldSystems.SdgIntegration
import SolvableDescentAndGrunwaldSystems.SdgBoundary
import SolvableDescentAndGrunwaldSystems.SdgSubdivision

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {A : Type*} [AddCommGroup A] {m n r : ℕ}

theorem vanish_segment (p : Fin (m+1) → Fin (m+1) → A)
    (hz : p 0 0 = 0) (hj : ∀ i : Fin m, p 0 i.castSucc + p i.castSucc i.succ = p 0 i.succ)
    (h : ∀ i : Fin m, p i.castSucc i.succ = 0) (x : Fin (m+1)) : p 0 x = 0 := by
  induction x using Fin.induction with
  | zero => exact hz
  | succ i ih => rw [← hj, h, ih, add_zero]

theorem adjacent_kernel (f : Fin (m+1) → Fin (n+1) → Fin (r+1) → A) :
    adjacent f = 0 ↔ ∃ a b c, f = faces a b c := by
  rw [← exact_kernel f 0 0 0]
  constructor
  · intro h i j k
    refine vanish_segment (fun x y => delta f x y 0 j 0 k)
      (degenerate _ _ _ _ _ _ _ (.inl rfl)) (fun _ => join_left _ _ _ _ _ _ _ _) ?_ i
    intro t
    refine vanish_segment (fun x y => delta f t.castSucc t.succ x y 0 k)
      (degenerate _ _ _ _ _ _ _ (.inr (.inl rfl))) (fun _ => join_middle _ _ _ _ _ _ _ _) ?_ j
    intro u
    refine vanish_segment (fun x y => delta f t.castSucc t.succ u.castSucc u.succ x y)
      (degenerate _ _ _ _ _ _ _ (.inr (.inr rfl))) (fun _ => join_right _ _ _ _ _ _ _ _) ?_ k
    exact fun v => congrFun (congrFun (congrFun h t) u) v
  · intro he
    obtain ⟨a,b,c,rfl⟩ := (exact_kernel _ _ _ _).mp he
    funext i j k
    exact faces_vanish _ _ _ _ _ _ _ _ _

end SolvableDescentAndGrunwaldSystems
