import AlgebraicLifting.MultiResultant.DixonQuotient

/-! At an affine common zero the left monomial vector kills every column.
The two free variables live in a polynomial tower, with no interpolation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant.Dixon

open EffectiveNS.Biprojective Finset
variable {a b : ℕ} {R S : Type} [CommRing R] [CommRing S]
open Polynomial Matrix

def liftCoeff (R : Type) [CommRing R] : R →+* R[X][X] := C.comp C

theorem column_coeff (m : Side a b → R) (j : Side a b) :
    ((∑ z : Side a b, liftCoeff R (m z) * right (X : R[X][X]) (C X) z).coeff
      (col j).1.val).coeff (col j).2.val = m j := by
  have eq (z : Side a b) :
      liftCoeff R (m z) * right (X : R[X][X]) (C X) z =
      C (C (m z) * X^(col z).2.val) * X^(col z).1.val := by
    rw [map_mul,map_pow,right,liftCoeff,RingHom.comp_apply]
    ring
  simp only [eq,finsetSum_coeff,coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp
  intro z _ hn
  split
  next he =>
    rw [coeff_C_mul_X_pow,ite_eq_right]
    intro hf
    exact hn ((col_bijective a b).1 (Prod.ext (Fin.ext he.symm) (Fin.ext hf.symm)))
  exact coeff_zero _

theorem quotient_tower (c : Index (degs a b) → R) (x y : R) :
    quotient (liftCoeff R ∘ c) (liftCoeff R x) (liftCoeff R y) X (C X) =
      ∑ j, liftCoeff R ((left x y ᵥ* matrix c) j) * right (X : R[X][X]) (C X) j := by
  rw [quotient,← map_matrix]
  refine sum_congr rfl fun j _ => ?_
  simp only [vecMul,dotProduct,map_sum,map_mul,sum_mul,left,map_pow,Matrix.map_apply]

theorem affine_vanish [IsDomain R] (ha : 0 < a) (hb : 0 < b)
    (c : Index (degs a b) → R) (x y : R) (h : ∀ i, evalAt c x y i = 0) :
    (matrix c).det = 0 := by
  have hx : liftCoeff R x - X ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (X_sub_C_ne_zero (C x))))
  have hy : liftCoeff R y - C X ≠ 0 := by
    exact sub_ne_zero.mpr fun he => X_sub_C_ne_zero y (sub_eq_zero.mpr (C_injective he).symm)
  have h₀ (i) : evalAt (liftCoeff R ∘ c) (liftCoeff R x) (liftCoeff R y) i = 0 := by
    simpa [evalAt,mon] using congrArg (liftCoeff R) (h i)
  have he := quotient_identity (liftCoeff R ∘ c) (liftCoeff R x) (liftCoeff R y) X (C X)
  rw [quotient_tower,alternant,h₀,h₀,h₀] at he
  simp only [zero_mul,mul_zero,sub_zero,add_zero] at he
  have hz := (mul_eq_zero.mp he).resolve_left (mul_ne_zero hx hy)
  have hw : left x y ᵥ* matrix c = 0 := by
    funext j
    rw [← column_coeff (left x y ᵥ* matrix c) j,hz,coeff_zero,coeff_zero]
    rfl
  by_contra hn
  have hn' := Matrix.eq_zero_of_vecMul_eq_zero hn hw
  obtain ⟨i,hi⟩ := (row_bijective a b).2 (⟨0,ha⟩,⟨0,by omega⟩)
  have := congrFun hn' i
  simp [left,hi] at this

theorem resultant_dvd_det (ha : 0 < a) (hb : 0 < b) (hd : Meets (degs a b)) :
    resultant (degs a b) hd ∣
      (matrix (MvPolynomial.X : Index (degs a b) → CoeffRing (degs a b))).det := by
  let d := degs a b
  apply (resultant_dvd hd _).mp
  have he : incidence d ∘ MvPolynomial.X = generic d := funext fun i => MvPolynomial.eval₂Hom_X' _ _ i
  rw [RingHom.map_det,RingHom.mapMatrix_apply,map_matrix,he]
  apply affine_vanish ha hb _ (chart d (.inr 0)) (chart d (.inr 1))
  intro i
  simpa only [evalAt,mon,value,term,chart,Sum.elim_inl,one_pow,one_mul,mul_one] using! generic_zero d i

end AlgebraicLifting.MultiResultant.Dixon
