import Char2Symplectic.Determinants

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic
open Matrix Polynomial
variable {ι R F K : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Field K]

omit [DecidableEq ι] in
theorem cancelPairs [CharP R 2] (f : ι → ι → R)
    (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 0 := by
  rw [← Fintype.sum_prod_type (fun x : ι × ι => f x.1 x.2)]
  refine Finset.sum_involution (fun x _ => x.swap) ?_ ?_ (by simp) (by simp)
  · rintro ⟨i,j⟩ _
    exact (congrArg (f i j + ·) (hs j i)).trans (CharTwo.add_self_eq_zero _)
  · rintro ⟨i,j⟩ _ hn he
    have : j = i := congrArg Prod.fst he
    subst j
    exact hn (hd i)

theorem evenLift [CharP R 2] (A B : Matrix ι ι R) (d : ι → R)
    (ha : Aᵀ = A) (hb : Bᵀ = B) (hd : ∀ i, d i ^ 2 = B i i) (u : R[X]) :
    (line A B + u • vecMulVec (C ∘ d) (C ∘ d)).det =
      (line A B).det + u * derivative (line A B).det := by
  have hm : (line A B)ᵀ = line A B := by
    rw [line,transpose_add,transpose_smul,show (C.mapMatrix A)ᵀ = C.mapMatrix A from
      congrArg C.mapMatrix ha,show (C.mapMatrix B)ᵀ = C.mapMatrix B from congrArg C.mapMatrix hb]
  rw [detOuter, hm,derivativeDet]
  congr 2
  let H := (line A B).adjugate
  have hh (i j : ι) : H j i = H i j :=
    congrArg (fun T => T i j) ((adjugate_transpose (line A B)).trans (congrArg adjugate hm))
  have he (i j : ι) : derivative (line A B j i) = C (B i j) := by
    have h : B j i = B i j := congrArg (fun T => T i j) hb
    simp [line, derivative_mul,h]
  simp_rw [he]
  simp only [dotProduct, mulVec, Function.comp_apply, Finset.mul_sum]
  apply sub_eq_zero.mp
  simp_rw [← Finset.sum_sub_distrib]
  apply cancelPairs
  · intro i j
    have h : B j i = B i j := congrArg (fun T => T i j) hb
    change C (d i) * (H i j * C (d j)) - H i j * C (B i j) =
      C (d j) * (H j i * C (d i)) - H j i * C (B j i)
    rw [hh i j,h]; ring
  · intro i
    rw [← hd i,map_pow]; ring

variable [Fintype F]
theorem gridZero (f : F →+* K) (p : K[X]) (hp : p.natDegree ≤ Fintype.card F)
    (hz : ∀ a, p.eval (f a) = 0) :
    p = C (p.coeff (Fintype.card F)) * (X ^ Fintype.card F - X) := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let r := p - C (p.coeff q) * (X ^ q - X)
  have hr : r.natDegree ≤ q-1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [show r = _ - _ from rfl,coeff_sub,coeff_C_mul,coeff_sub,coeff_X_pow,coeff_X,
      ite_eq_right (show 1 ≠ n by omega)]
    by_cases h : n = q
    · simp [h]
    simp [h,coeff_eq_zero_of_natDegree_lt (show p.natDegree < n by change _ ≤ q at hp; omega)]
  apply sub_eq_zero.mp
  apply eq_of_natDegree_lt_card_of_eval_eq r 0 f.injective
  · intro a
    have he : f a ^ q = f a := (map_pow f a q).symm.trans (congrArg f (FiniteField.pow_card a))
    simp [r,hz,he]
  · rw [natDegree_zero,max_eq_left (Nat.zero_le _)]
    exact lt_of_le_of_lt hr (by change q - 1 < q; omega)

theorem killed [CharP K 2] (f : F →+* K) (p : K[X]) (hp : p.natDegree ≤ Fintype.card F)
    (hz : ∀ a, p.eval (f a) = 0) :
    p + (X ^ Fintype.card F + X) * derivative p = 0 := by
  have hc : (Fintype.card F : K) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg f (FiniteField.cast_card_eq_zero F)
  rw [gridZero f p hp hz,CharTwo.sub_eq_add,derivative_mul,derivative_C,
    map_add,derivative_X_pow,hc,derivative_X,map_zero,zero_mul,zero_mul,
    zero_add,zero_add,mul_one,mul_comm _ (C _),CharTwo.add_self_eq_zero]

def bend (q : ℕ) (B : Matrix ι ι R) (d : ι → R) (t : R) :=
  t • B + (t^q + t) • vecMulVec d d

theorem descendDet [CharP K 2] (f : F →+* K) (A B : Matrix ι ι K) (d : ι → K)
    (ha : Aᵀ = A) (hb : Bᵀ = B) (hd : ∀ i, d i ^ 2 = B i i)
    (hr : B.rank ≤ Fintype.card F) (t : K)
    (ht : (A + bend (Fintype.card F) B d t).det ≠ 0) :
    ∃ a, (A + f a • B).det ≠ 0 := by
  by_contra! h
  have hz (a : F) : (line A B).det.eval (f a) = 0 := by
    change evalRingHom (f a) _ = _
    rw [RingHom.map_det,evalLine,h]
  have hh := (evenLift A B d ha hb hd (X^Fintype.card F + X)).trans
    (killed f _ ((lineDegree A B).trans hr) hz)
  apply ht
  have he := congrArg (evalRingHom t) hh
  rw [RingHom.map_det,map_add,evalLine,map_zero] at he
  rw [bend, ← add_assoc]
  convert he using 2
  ext i j
  simp [vecMulVec]

end Char2Symplectic
