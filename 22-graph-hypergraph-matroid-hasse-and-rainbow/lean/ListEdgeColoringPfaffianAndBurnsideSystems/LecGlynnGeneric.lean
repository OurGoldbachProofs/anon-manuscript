import ListEdgeColoringPfaffianAndBurnsideSystems.LecGlynnExpand
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Glynn

variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] {q : ℕ}

noncomputable def generic (I R : Type) [CommRing R] : Matrix I I (MvPolynomial (I × I) R) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

noncomputable def profile (A : I → I → ℕ) : (I × I) →₀ ℕ :=
  Finsupp.indicator Finset.univ fun z _ => A z.1 z.2

@[simp] theorem profile_apply (A : I → I → ℕ) (i j : I) : profile A (i, j) = A i j := by
  simp [profile, Finsupp.indicator_apply]

theorem profile_injective : Function.Injective (profile (I := I)) := by
  intro A B h
  funext i j
  simpa using DFunLike.congr_fun h (i, j)

def entries (L : I → Line I q) : I → I → ℕ := fun i => (L i).val

theorem entries_injective : Function.Injective (entries (I := I) (q := q)) := by
  intro L T h
  funext i
  exact Subtype.ext (congrFun h i)

theorem generic_weight (L : I → Line I q) :
    (∏ i, lineWeight (generic I R) i (L i)) =
      MvPolynomial.C (∏ i, (Nat.multinomial Finset.univ (L i).val : R)) *
        ∏ z : I × I, MvPolynomial.X z ^ entries L z.1 z.2 := by
  simp only [lineWeight, generic, Matrix.of_apply, Finset.prod_mul_distrib, map_prod,
    MvPolynomial.C_eq_natCast, Fintype.prod_prod_type, entries]

theorem generic_weight_coeff (L : I → Line I q) (A : I → I → ℕ) :
    (∏ i, lineWeight (generic I R) i (L i)).coeff (profile A) =
      if A = entries L then ∏ i, (Nat.multinomial Finset.univ (L i).val : R) else 0 := by
  classical
  rw [generic_weight, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_prod_X_pow]
  change _ * (if profile A = profile (entries L) then 1 else 0) = _
  simp only [profile_injective.eq_iff, mul_ite, mul_zero, mul_one]

theorem generic_extract (L : I → Line I q) (hc : ∀ j, column L j = q - 1) :
    (extract q (generic I R)).coeff (profile (entries L)) =
      ∏ i, (Nat.multinomial Finset.univ (L i).val : R) := by
  classical
  rw [extract_expansion, MvPolynomial.coeff_sum, Finset.sum_eq_single L]
  · rw [ite_eq_left hc, generic_weight_coeff, ite_eq_left rfl]
  · intro B _ h
    split
    · rw [generic_weight_coeff, ite_eq_right (entries_injective.ne (Ne.symm h))]
    simp
  simp

theorem generic_coeff (A : I → I → ℕ) (hr : ∀ i, ∑ j, A i j = q - 1)
    (hc : ∀ j, ∑ i, A i j = q - 1) :
    (extract q (generic I R)).coeff (profile A) =
      ∏ i, (Nat.multinomial Finset.univ (A i) : R) :=
  generic_extract (q := q) (fun i => ⟨A i,
    Finset.mem_piAntidiag.mpr ⟨hr i, fun j _ => Finset.mem_univ j⟩⟩) hc

end Lec.Glynn
