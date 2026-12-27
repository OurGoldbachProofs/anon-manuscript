import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdJet
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

def ramified : GaussianInt := ⟨1,1⟩

def gi : GaussianInt := ⟨0,1⟩

theorem ramifiedSquare : ramified * ramified = (↑(2:ℕ):GaussianInt)*gi := by decide

theorem gaussianReduction :
    NoZeroDivisors GaussianInt ∧
    ∃ (S : Type) (_ : CommRing S) (f : GaussianInt →+* S),
      Function.Surjective f ∧ (2:S) = 0 ∧ f ramified ≠ 0 ∧ f ramified * f ramified = 0 := by
  let I := Ideal.span ({2} : Set GaussianInt)
  let f := Ideal.Quotient.mk I
  have ht : f 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  refine ⟨inferInstance, _, inferInstance, f, Ideal.Quotient.mk_surjective, by simpa only [map_ofNat] using ht, ?_, ?_⟩
  · intro h
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    rw [two_mul] at hw
    have hi := congrArg Zsqrtd.im hw
    rw [Zsqrtd.im_add] at hi
    change (1:ℤ) = _ at hi
    omega
  · rw [← map_mul, ramifiedSquare, map_mul]
    norm_num at ht ⊢
    rw [ht, zero_mul]

theorem gaussianNoLift (x y : GaussianInt) :
    ¬∃ d : GaussianInt, (ramified+↑(2:ℕ)*x)*(ramified+↑(2:ℕ)*y)=(↑(2:ℕ):GaussianInt)^2*d := by
  let f := Zsqrtd.lift (d := -1) (R := ZMod 2) ⟨1, by decide⟩
  exact jetScalarWall f _ _ _ 2 (by decide) ramifiedSquare
    (by decide) (by decide) (by decide) x y

end KaplanskyCharZeroAndTorsionFreeGroupRings
