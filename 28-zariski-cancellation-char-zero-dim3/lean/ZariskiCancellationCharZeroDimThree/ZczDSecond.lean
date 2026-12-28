import ZariskiCancellationCharZeroDimThree.ZczDDomain
import ZariskiCancellationCharZeroDimThree.ZczDPoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k : Type} [Field k]

def x₂ (k : Type) [Field k] : A₂ k := Charts.coord (relation k 2) 0
def y₂ (k : Type) [Field k] : A₂ k := Charts.coord (relation k 2) 1
def z₂ (k : Type) [Field k] : A₂ k := Charts.coord (relation k 2) 2

theorem second_eq (k : Type) [Field k] : x₂ k ^ 2 * y₂ k = z₂ k ^ 2 - 1 :=
  coord_eq k 2

def section₂ (a : k) : A₂ k →ₐ[k] k :=
  Charts.atPoint (h := relation k 2) (xyz a 0 1)
    ((relation_iff _ 2).mpr (by rw [xyz_one, xyz_two, mul_zero, one_pow, sub_self]))

theorem section₂_x (a : k) : section₂ a (x₂ k) = a := by
  rw [section₂, x₂, Charts.atPoint_coord, xyz_zero]

theorem x₂_not_scalar (c : k) : algebraMap k (A₂ k) c ≠ x₂ k := by
  intro h
  have e := congrArg (section₂ (c+1)) h
  rw [AlgHom.commutes, section₂_x] at e
  change c = c + 1 at e
  exact one_ne_zero (add_left_cancel (e.symm.trans (add_zero c).symm))

theorem y₂_nonzero (k : Type) [Field k] : y₂ k ≠ 0 := by
  let f : A₂ k →ₐ[k] k := Charts.atPoint (h := relation k 2) (xyz 0 1 1)
    ((relation_iff _ 2).mpr (by rw [xyz_zero, xyz_one, xyz_two]; simp))
  intro he
  have h := congrArg f he
  rw [map_zero, y₂] at h
  unfold f at h
  rw [Charts.atPoint_coord, xyz_one] at h
  exact one_ne_zero h

theorem second_induction {P : A₂ k → Prop}
    (hC : ∀ c : k, P (algebraMap k (A₂ k) c))
    (hadd : ∀ a b, P a → P b → P (a+b))
    (hx : ∀ a, P a → P (a*x₂ k))
    (hy : ∀ a, P a → P (a*y₂ k))
    (hz : ∀ a, P a → P (a*z₂ k)) (a : A₂ k) : P a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span {relation k 2}) a
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show (MvPolynomial.C c : MvPolynomial (Fin 3) k) = algebraMap k _ c from rfl,
      AlgHom.commutes]
    exact hC c
  | add p q hp hq => rw [map_add]; exact hadd _ _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    fin_cases i
    · exact hx _ hp
    · exact hy _ hp
    · exact hz _ hp

theorem second_ext {f g : A₂ k →ₐ[k] A₂ k} (hx : f (x₂ k) = g (x₂ k))
    (hy : f (y₂ k) = g (y₂ k)) (hz : f (z₂ k) = g (z₂ k)) : f = g :=
  extSurface (k := k) (R := A₂ k) (n := 2) (f := f) (g := g) hx hy hz

end ZariskiCancellationCharZeroDimThree.Danielewski
