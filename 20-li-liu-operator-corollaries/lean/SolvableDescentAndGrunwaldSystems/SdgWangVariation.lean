import SolvableDescentAndGrunwaldSystems.SdgWangClass
import SolvableDescentAndGrunwaldSystems.SdgFaces
import SolvableDescentAndGrunwaldSystems.SdgLinearity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {X Y Z : Type*}

theorem odd_class_constant (m a : ℕ) (h : Odd a) : wangClass m a = wangClass m 1 := by
  obtain ⟨n,rfl⟩ := h
  rw [wang_add,two_mul n,wang_add,wang_twice,zero_add]

theorem invisible_wang (m : ℕ) (a : X → Y → Z → ℕ) (ha : ∀ i j k, Odd (a i j k))
    (f : X → Y → Z → ZMod (2*m)) (x u : X) (y v : Y) (z w : Z) :
    delta (fun i j k => f i j k + wangClass m (a i j k)) x u y v z w =
      delta f x u y v z w := by
  have he : (fun i j k => wangClass m (a i j k)) = (fun _ _ _ => wangClass m 1) :=
    funext fun i => funext fun j => funext fun k => odd_class_constant m _ (ha i j k)
  rw [delta_add f (fun i j k => wangClass m (a i j k)),he,omit_left,add_zero]

end SolvableDescentAndGrunwaldSystems
