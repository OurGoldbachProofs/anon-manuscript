import SolvableDescentAndGrunwaldSystems.SdgFaces
import SolvableDescentAndGrunwaldSystems.SdgLinearity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! The six faces at a fixed origin reconstruct the entire kernel. -/
variable {X Y Z A : Type*} [AddCommGroup A]

theorem exact_kernel (f : X → Y → Z → A) (x : X) (y : Y) (z : Z) :
    (∀ i j k, delta f x i y j z k = 0) ↔
    ∃ a b c, f = faces a b c := by
  constructor
  · intro h
    refine ⟨fun i j => f i j z, fun i k => f i y k - f i y z,
      fun j k => f x j k - f x j z - f x y k + f x y z, ?_⟩
    funext i j k
    calc
      _ = delta f x i y j z k + faces (fun u v => f u v z)
          (fun u w => f u y w - f u y z)
          (fun v w => f x v w - f x v z - f x y w + f x y z) i j k := by
            simp only [delta, square, faces]
            abel
      _ = _ := by rw [h, zero_add]
  · rintro ⟨a,b,c,rfl⟩
    exact fun i j k => faces_vanish a b c x i y j z k

theorem same_variation (f g : X → Y → Z → A) (x : X) (y : Y) (z : Z) :
    (∀ i j k, delta f x i y j z k = delta g x i y j z k) ↔
    ∃ a b c, (fun i j k => f i j k - g i j k) = faces a b c := by
  rw [← exact_kernel _ x y z]
  simp only [delta_sub, sub_eq_zero]

end SolvableDescentAndGrunwaldSystems
