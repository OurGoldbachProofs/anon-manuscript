import CaccettaHaggkvistFlagAlgebraSystems.ChcMass
import CaccettaHaggkvistFlagAlgebraSystems.ChcOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

variable {V : Type}

def labels (g : V → V → V → V → ℤ) (x y z w : V) : ℤ :=
  g x y z w +
  g x y w z +
  g x z y w +
  g x z w y +
  g x w y z +
  g x w z y +
  g y x z w +
  g y x w z +
  g y z x w +
  g y z w x +
  g y w x z +
  g y w z x +
  g z x y w +
  g z x w y +
  g z y x w +
  g z y w x +
  g z w x y +
  g z w y x +
  g w x y z +
  g w x z y +
  g w y x z +
  g w y z x +
  g w z x y +
  g w z y x

theorem sum_labels (s : Finset V) (g : V → V → V → V → ℤ) :
    total s (labels g) = 24 * total s g := by
  have h0132 : total s (fun x y z w => g x y w z) = total s g :=
    (swapLast s (fun x y z w => g x y z w))
  have h0213 : total s (fun x y z w => g x z y w) = total s g :=
    (swapMiddle s (fun x y z w => g x y z w))
  have h0231 : total s (fun x y z w => g x z w y) = total s g :=
    (swapMiddle s (fun x y z w => g x y w z)).trans h0132
  have h0312 : total s (fun x y z w => g x w y z) = total s g :=
    (swapLast s (fun x y z w => g x z y w)).trans h0213
  have h0321 : total s (fun x y z w => g x w z y) = total s g :=
    (swapMiddle s (fun x y z w => g x w y z)).trans h0312
  have h1023 : total s (fun x y z w => g y x z w) = total s g :=
    (swapFirst s (fun x y z w => g x y z w))
  have h1032 : total s (fun x y z w => g y x w z) = total s g :=
    (swapFirst s (fun x y z w => g x y w z)).trans h0132
  have h1203 : total s (fun x y z w => g y z x w) = total s g :=
    (swapFirst s (fun x y z w => g x z y w)).trans h0213
  have h1230 : total s (fun x y z w => g y z w x) = total s g :=
    (swapFirst s (fun x y z w => g x z w y)).trans h0231
  have h1302 : total s (fun x y z w => g y w x z) = total s g :=
    (swapFirst s (fun x y z w => g x w y z)).trans h0312
  have h1320 : total s (fun x y z w => g y w z x) = total s g :=
    (swapFirst s (fun x y z w => g x w z y)).trans h0321
  have h2013 : total s (fun x y z w => g z x y w) = total s g :=
    (swapMiddle s (fun x y z w => g y x z w)).trans h1023
  have h2031 : total s (fun x y z w => g z x w y) = total s g :=
    (swapMiddle s (fun x y z w => g y x w z)).trans h1032
  have h2103 : total s (fun x y z w => g z y x w) = total s g :=
    (swapFirst s (fun x y z w => g z x y w)).trans h2013
  have h2130 : total s (fun x y z w => g z y w x) = total s g :=
    (swapFirst s (fun x y z w => g z x w y)).trans h2031
  have h2301 : total s (fun x y z w => g z w x y) = total s g :=
    (swapMiddle s (fun x y z w => g y w x z)).trans h1302
  have h2310 : total s (fun x y z w => g z w y x) = total s g :=
    (swapFirst s (fun x y z w => g z w x y)).trans h2301
  have h3012 : total s (fun x y z w => g w x y z) = total s g :=
    (swapLast s (fun x y z w => g z x y w)).trans h2013
  have h3021 : total s (fun x y z w => g w x z y) = total s g :=
    (swapMiddle s (fun x y z w => g w x y z)).trans h3012
  have h3102 : total s (fun x y z w => g w y x z) = total s g :=
    (swapFirst s (fun x y z w => g w x y z)).trans h3012
  have h3120 : total s (fun x y z w => g w y z x) = total s g :=
    (swapFirst s (fun x y z w => g w x z y)).trans h3021
  have h3201 : total s (fun x y z w => g w z x y) = total s g :=
    (swapMiddle s (fun x y z w => g w y x z)).trans h3102
  have h3210 : total s (fun x y z w => g w z y x) = total s g :=
    (swapFirst s (fun x y z w => g w z x y)).trans h3201

  have hadd (f k : V → V → V → V → ℤ) :
      total s (fun x y z w => f x y z w + k x y z w) = total s f + total s k := by
    simp only [total, Finset.sum_add_distrib]
  unfold labels
  simp only [hadd,
    h0132, h0213, h0231, h0312, h0321, h1023,
    h1032, h1203, h1230, h1302, h1320, h2013,
    h2031, h2103, h2130, h2301, h2310, h3012,
    h3021, h3102, h3120, h3201, h3210]
  ring

theorem labels_orbit {A : V → V → Prop} (ho : Oriented A) (x y z w : V) :
    labels (value A) x y z w = orbit (mark A x y) (mark A x z) (mark A x w)
      (mark A y z) (mark A y w) (mark A z w) := by
  simp only [labels, value, orbit, ← mark_rev ho x y, ← mark_rev ho x z, ← mark_rev ho x w, ← mark_rev ho y z, ← mark_rev ho y w, ← mark_rev ho z w]

end Chc
