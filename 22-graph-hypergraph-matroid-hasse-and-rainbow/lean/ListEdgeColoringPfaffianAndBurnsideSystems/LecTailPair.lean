import ListEdgeColoringPfaffianAndBurnsideSystems.LecParallelFamily
import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewUniversal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Tail

variable {m d : ℕ} (J : Anti.I m ≃ Option (Fin d))

theorem weighted_pair {R : Type} [CommRing R] (w : Fin m → R) :
    Skew.raw (Skew.incidence (Skew.pairSystem m) w) =
      2 ^ m * (m.factorial : R) * ∏ i, w i := by
  rw [Skew.raw_incidence]
  let f := fun σ : Equiv.Perm (Fin m) => (σ : Fin m → Fin m)
  have hi : Function.Injective f := fun _ _ h => Equiv.ext (congrFun h)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
    (f := fun a => Skew.parityOf R (Skew.endpoints (Skew.pairSystem m) a) *
      ∏ i, w (a i)) ?_, Finset.sum_image hi.injOn]
  · simp only [f,Skew.pairSystem_perm,one_mul,Equiv.prod_comp,Finset.sum_const,
      Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
  intro a _ ha
  rw [Skew.pairSystem_bad a (fun hb => ha
    (Finset.mem_image.mpr ⟨Equiv.ofBijective a hb,Finset.mem_univ _,rfl⟩)),zero_mul]

abbrev Z (m : ℕ) := MvPolynomial (Fin m) ℚ
abbrev XZ (m d : ℕ) := MvPolynomial (Complete.Edge d) (Z m)

noncomputable def joined : Matrix (Anti.I m) (Anti.I m) (XZ m d) :=
  Skew.incidence (Minus.ends J) MvPolynomial.X +
    Skew.incidence (Skew.pairSystem m) (fun i => (MvPolynomial.C (MvPolynomial.X i) : XZ m d))

noncomputable def series : XZ m d := Skew.raw (joined J)

def scale (m : ℕ) : ℚ := 2 ^ m * m.factorial

theorem scale_ne (m : ℕ) : scale m ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by decide)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem constant_matrix :
    MvPolynomial.constantCoeff.mapMatrix (joined J) =
      Skew.incidence (Skew.pairSystem m) MvPolynomial.X := by
  rw [joined,map_add,Skew.map_incidence,Skew.map_incidence]
  ext i j
  simp [Skew.incidence]

theorem constant_series :
    MvPolynomial.constantCoeff (series J) =
      MvPolynomial.monomial (Sign.squarefree (Fin m)) (scale m) := by
  rw [series,Skew.map_raw,constant_matrix,weighted_pair,MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (by simp)]
  simp [scale, map_ofNat]

end Tail

end Lec
