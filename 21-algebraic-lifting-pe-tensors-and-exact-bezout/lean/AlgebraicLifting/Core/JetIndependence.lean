import AlgebraicLifting.Core.Selection

/-! # Independence of interpolated monomials in a system of parameters

A formal lift with right hand side t times a tuple of independent
indeterminates separates all monomials, including in positive characteristic.
-/

noncomputable section
namespace AlgebraicLifting.Core.Simplex
open MvPolynomial
variable {ι K L S B : Type} [Field K] [Field L] [Fintype ι]

def mon (f : ι → MvPolynomial ι K) (a : ι → ℕ) := ∏ i, f i ^ a i

theorem mon_X (a : ι → ℕ) :
    mon (X : ι → MvPolynomial ι K) a = term (Finsupp.equivFunOnFinite.symm a) := by
  classical
  rw [term,monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (by simp)]
  rfl

variable [Fintype B]

theorem separate (a : B → ι → ℕ) (ha : Function.Injective a)
    (e : MvPolynomial ι K →+* L) (he : Function.Injective e) (c : B → K)
    (h : ∑ b, PowerSeries.C (e (C (c b))) *
      ∏ i, (PowerSeries.X * PowerSeries.C (e (X i))) ^ (a b i) = 0) :
    ∀ b, c b = 0 := by
  classical
  let z (b : B) := Finsupp.equivFunOnFinite.symm (a b)
  have hi : Function.Injective z := Finsupp.equivFunOnFinite.symm.injective.comp ha
  have hm (b : B) : PowerSeries.C (e (C (c b))) *
      ∏ i, (PowerSeries.X * PowerSeries.C (e (X i))) ^ (a b i) =
      PowerSeries.C (e (monomial (z b) (c b))) * PowerSeries.X ^ (∑ i, a b i) := by
    simp only [mul_pow, Finset.prod_mul_distrib,← Finset.prod_pow_eq_pow_sum]
    rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_mul]
    simp only [map_prod,map_pow,z,Finsupp.equivFunOnFinite_symm_apply_apply]
    ring
  simp_rw [hm] at h
  intro b
  let n := ∑ i, a b i
  have hc := congrArg (PowerSeries.coeff n) h
  simp only [map_sum,PowerSeries.coeff_C_mul_X_pow,map_zero] at hc
  have hh : ∑ j, (if n = ∑ i, a j i then monomial (z j) (c j) else 0) = 0 := by
    apply he
    simpa only [map_sum,apply_ite e,map_zero] using hc
  have hv := congrArg (fun t : MvPolynomial ι K => t.coeff (z b)) hh
  rw [coeff_sum,Finset.sum_eq_single b] at hv
  · simpa [n,coeff_monomial] using hv
  · intro i _ hne
    split <;> simp [hi.eq_iff,hne]
  · simp

variable [DecidableEq ι] [Fintype S] [DecidableEq S]

theorem interpolate_independent (f : ι → MvPolynomial ι K) (x : S → ι → K)
    (hz : ∀ s i, eval (x s) (f i) = 0)
    (hj : ∀ s, (Matrix.of fun i j => eval (x s) (pderiv j (f i))).det ≠ 0)
    (p : S → MvPolynomial ι K) (hp : ∀ s u, eval (x s) (p u) = if s = u then 1 else 0)
    (a : B → ι → ℕ) (ha : Function.Injective a) :
    LinearIndependent K (fun z : S × B => p z.1 * mon f (a z.2)) := by
  classical
  let R := MvPolynomial ι K
  let L := FractionRing R
  let e := algebraMap R L
  let q := e.comp (C : K →+* R)
  let F := fun i => MvPolynomial.map q (f i)
  let G : ι → MvPolynomial ι L := fun i => -C (e (X i))
  have hF (s : S) (i : ι) : eval (q ∘ x s) (F i) = 0 := by
    simp only [F,mapPoint,hz,map_zero]
  have hJ (s : S) : (Matrix.of fun i j => eval (q ∘ x s) (pderiv j (F i))).det ≠ 0 := by
    simp only [F,pderiv_map,mapPoint]
    have H := (map_ne_zero_iff q q.injective).mpr (hj s)
    rw [RingHom.map_det] at H
    exact H
  choose y hy hfy using fun s => pencilLift F G (q ∘ x s) (hF s) (hJ s)
  let φ (s : S) := (aeval (y s)).toRingHom.comp (MvPolynomial.map q)
  have hyf (s : S) (i : ι) : φ s (f i) = PowerSeries.X * PowerSeries.C (e (X i)) := by
    have h := hfy s i
    simp only [G,map_neg, aeval_C, mul_neg,← sub_eq_add_neg, sub_eq_zero] at h
    exact h
  let M : Matrix S S (PowerSeries L) := Matrix.of fun s u => φ s (p u)
  have hM : IsUnit M := by
    have heq : PowerSeries.constantCoeff.mapMatrix M = 1 := by
      ext s u
      change PowerSeries.constantCoeff (aeval (y s) (MvPolynomial.map q (p u))) = _
      rw [constant_aeval (hy s),mapPoint,hp,Matrix.one_apply]
      split <;> simp
    rw [Matrix.isUnit_iff_isUnit_det,PowerSeries.isUnit_iff_constantCoeff,RingHom.map_det,heq,
      Matrix.det_one]
    exact isUnit_one
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let v (u : S) := ∑ b, PowerSeries.C (q (c (u,b))) *
    ∏ i, (PowerSeries.X * PowerSeries.C (e (X i))) ^ (a b i)
  have hv : v = 0 := by
    apply Matrix.mulVec_injective_of_isUnit hM
    rw [Matrix.mulVec_zero]
    funext s
    have ht := congrArg (φ s) hc
    have hq (z : K) : φ s (C z) = PowerSeries.C (q z) := by
      change aeval (y s) (MvPolynomial.map q (C z)) = _
      rw [map_C,aeval_C]; rfl
    simp only [Fintype.sum_prod_type,smul_eq_C_mul,map_sum,map_mul,hq,mon,map_prod,map_pow,hyf,map_zero] at ht
    simp only [Matrix.mulVec,dotProduct,M,Matrix.of_apply,v, Finset.mul_sum, Pi.zero_apply]
    refine Eq.trans (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun b _ => ?_) ht
    ring
  rintro ⟨u,b⟩
  exact separate a ha e (IsFractionRing.injective _ _) (fun i => c (u,i)) (congrFun hv u) b

end AlgebraicLifting.Core.Simplex
