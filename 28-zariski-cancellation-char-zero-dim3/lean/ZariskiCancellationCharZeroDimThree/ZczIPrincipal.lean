import ZariskiCancellationCharZeroDimThree.ZczEAction
import Mathlib.Algebra.Polynomial.Degree.Domain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Asanuma

noncomputable section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [IsDomain A]

/-- If an involution of the cylinder preserves the principal ideal of a
constant, it sends the generator to an associate. Evaluation at the origin
removes the ambiguity by a unit. -/
theorem involution_principal {f : A →ₐ[k] Polynomial A}
    (h : expPoint f f Polynomial.X = Polynomial.CAlgHom)
    (h0 : ∀ a, (f a).eval 0 = a) (a : A) (ha : Polynomial.C a ∣ f a) :
    f a = Polynomial.C a := by
  by_cases hz : a = 0
  · rw [hz, map_zero, map_zero]
  have he := DFunLike.congr_fun h a
  change Polynomial.aevalTower f Polynomial.X (f a) = Polynomial.C a at he
  have hd := map_dvd (Polynomial.aevalTower f Polynomial.X) ha
  rw [Polynomial.aevalTower_C, he] at hd
  have hne : Polynomial.C a ≠ 0 := Polynomial.C_ne_zero.mpr hz
  have hn := Polynomial.natDegree_le_of_dvd hd hne
  rw [Polynomial.natDegree_C] at hn
  have hc := Polynomial.eq_C_of_natDegree_le_zero hn
  have e := h0 a
  rw [hc, Polynomial.eval_C] at e
  rw [hc, e]

end

end ZariskiCancellationCharZeroDimThree.Asanuma
