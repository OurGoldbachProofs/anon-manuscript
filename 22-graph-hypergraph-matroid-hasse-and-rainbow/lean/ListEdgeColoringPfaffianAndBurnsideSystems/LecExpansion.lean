import ListEdgeColoringPfaffianAndBurnsideSystems.LecPairProduct
import ListEdgeColoringPfaffianAndBurnsideSystems.LecDirection
import ListEdgeColoringPfaffianAndBurnsideSystems.LecHomogeneous

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Minus

variable {m d : ℕ}

noncomputable def innerVar (p : ℕ) (i : Anti.I m) :
    MvPolynomial (Anti.I m) (MvPolynomial (Anti.I m) (ZMod p)) :=
  MvPolynomial.C (MvPolynomial.X i)

noncomputable def outerVar (p : ℕ) (i : Anti.I m) :
    MvPolynomial (Anti.I m) (MvPolynomial (Anti.I m) (ZMod p)) :=
  MvPolynomial.X i

theorem markers (p : ℕ) (a : Anti.I m ≃ Fin (2 * m)) (σ : Equiv.Perm (Anti.I m)) :
    ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Anti.I m) (MvPolynomial (Anti.I m) (ZMod p))) *
      (∏ i, (innerVar p i ^ (2 * m - 1 - (a (σ i)).val) * outerVar p i ^ (a (σ i)).val)) =
      MvPolynomial.C (Anti.coef p a σ) * ∏ i, MvPolynomial.X i ^ Anti.power a σ i := by
  rw [Anti.coef, map_mul, map_intCast, map_prod, Finset.prod_mul_distrib, mul_assoc]
  simp only [map_pow, Anti.power, innerVar, outerVar]

variable (J : Anti.I m ≃ Option (Fin d))

theorem marker_pair {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T)
    (x y : R) (u v : T) :
    φ (Skew.eps true * x) * v + φ (Skew.eps false * y) * u = φ y * u - φ x * v := by
  simp [Skew.eps, sub_eq_add_neg]
  rw [add_comm]

theorem direction_factor (p : ℕ) (e : Complete.Edge d) :
    (∑ i, MvPolynomial.C (direction J p e i) * MvPolynomial.X i) =
      innerVar p (ends J e true) * outerVar p (ends J e false) -
      innerVar p (ends J e false) * outerVar p (ends J e true) := by
  simp only [direction, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hb (b : Bool) :
      (∑ i, MvPolynomial.C (if ends J e b = i then Skew.eps b *
        (MvPolynomial.X (ends J e (!b)) : MvPolynomial (Anti.I m) (ZMod p)) else 0) *
        MvPolynomial.X i) =
      MvPolynomial.C (Skew.eps b * (MvPolynomial.X (ends J e (!b)) :
        MvPolynomial (Anti.I m) (ZMod p))) * MvPolynomial.X (ends J e b) := by
    rw [Fintype.sum_eq_single (ends J e b)]
    · rw [ite_eq_left rfl]
    intro i hi
    rw [ite_eq_right (Ne.symm hi), map_zero, zero_mul]
  simp only [hb, Fintype.sum_bool]
  exact marker_pair MvPolynomial.C (MvPolynomial.X (ends J e false))
    (MvPolynomial.X (ends J e true)) (outerVar p (ends J e false)) (outerVar p (ends J e true))

theorem expansion (hd : d + 1 = 2 * m) (p : ℕ) :
    (∏ e, ∑ i, MvPolynomial.C (direction J p e i) * MvPolynomial.X i) =
      ∑ σ, MvPolynomial.C (Anti.coef p (idx J hd) σ) *
        ∏ i, MvPolynomial.X i ^ Anti.power (idx J hd) σ i := by
  simp only [direction_factor]
  rw [ordered_product J hd (fun i j => innerVar p i * outerVar p j - innerVar p j * outerVar p i),
    homogeneous (idx J hd) (outerVar p) (innerVar p)]
  exact Finset.sum_congr rfl fun σ _ => markers p _ σ

end Lec.Minus
