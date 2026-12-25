import AffineShiftedStrip.Totient
import AffineShiftedStrip.LocalDensity

/-! The unit test only needs reduction to the radical. Thus the CRT sum
works for every monic modulus, including repeated factors. -/
namespace AffineShiftedStrip.Places
open Finset Polynomial Singular AffineShiftedStrip.Affine
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

section Finite
variable {R S : Type*} [CommRing R] [Fintype R] [CommRing S] [Fintype S]

theorem push_uniform (ρ : R →+* S) (onto : Function.Surjective ρ) (f : S → ℝ) :
    (∑ x, f (ρ x)) = (Fintype.card R:ℝ)/Fintype.card S * ∑ y, f y := by
  rw [mul_sum]
  have eq (y : S) : (Fintype.card R:ℝ)/Fintype.card S * f y =
      ∑ x : R, (if ρ x = y then (1:ℝ) else 0)*f y := by
    rw [← sum_mul,fiber_mass ρ onto]
  simp only [eq]
  conv_rhs => rw [sum_comm]
  simp

theorem remove_multiplier (p s : Rˣ) (t : R) :
    J (perm p s t) = ∑ x, starUnit x * starUnit (x+t) := by
  rw [J_eq,intersection]
  refine Fintype.sum_equiv s.mulLeft _ _ fun x => ?_
  change _ = starUnit (↑s * x) * starUnit (↑s * x + t)
  by_cases hz : IsUnit x <;> simp [starUnit,IsUnit.mul_iff,hz]

def nz (x : R) : ℝ := if x = 0 then 0 else 1

theorem shift_sum (t : R) :
    (∑ x, nz x * nz (x+t)) = (Fintype.card R:ℝ) - (2 - if t = 0 then 1 else 0) := by
  have f (x : R) : nz x * nz (x+t) = 1 - (if x = 0 then (1:ℝ) else 0) -
      (if x = -t then (1:ℝ) else 0) + (if x = 0 then (if t = 0 then (1:ℝ) else 0) else 0) := by
    by_cases hx : x = 0
    · subst x
      by_cases ht : t = 0 <;> simp [nz,ht]
    simp only [nz,hx,add_eq_zero_iff_eq_neg,↓reduceIte]
    split <;> norm_num
  simp only [f,sum_add_distrib,sum_sub_distrib]
  simp
  ring

theorem independent_shifts {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ι → Type*} [∀ i, CommRing (B i)] [∀ i, Fintype (B i)]
    (ρ : R →+* ∀ i, B i) (onto : Function.Surjective ρ)
    (test : ∀ x, starUnit x = ∏ i, nz (ρ x i)) (p s : Rˣ) (t : R) :
    J (perm p s t) = (Fintype.card R:ℝ) *
      ∏ i, (1 - (2-(if ρ t i = 0 then (1:ℝ) else 0))/Fintype.card (B i)) := by
  let f : (∀ i, B i) → ℝ := fun b => ∏ i, nz (b i) * nz (b i+ρ t i)
  have hsum : J (perm p s t) = ∑ x, f (ρ x) := by
    rw [remove_multiplier]
    apply sum_congr rfl
    intro x _
    simp only [test,← prod_mul_distrib,map_add,Pi.add_apply,f]
  rw [hsum,push_uniform ρ onto]
  unfold f
  rw [← Fintype.prod_sum (κ := B) (fun i x => nz x * nz (x+ρ t i)),
    Fintype.card_pi,Nat.cast_prod,div_mul_eq_mul_div, mul_div_assoc,← prod_div_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [shift_sum,sub_div,div_self (by positivity)]

end Finite

variable {K : Type*} [Field K] (s : Finset (Place K)) (h : K[X])

abbrev Factor := ↥(slopeSet (divOn s h))
def primeAt (i : Factor s h) := polyAt s i.val

theorem prime_dvd (i : Factor s h) : primeAt s h i ∣ h := (mem_filter.mp i.2).2

def reduction : AdjoinRoot h →+* ∀ i : Factor s h, AdjoinRoot (primeAt s h i) :=
  Ideal.Quotient.lift (Ideal.span {h}) (RingHom.pi fun i => AdjoinRoot.mk (primeAt s h i))
    (by
      intro A hA
      funext i
      exact AdjoinRoot.mk_eq_zero.mpr ((prime_dvd s h i).trans (Ideal.mem_span_singleton.mp hA)))

theorem reduce_mk (A : K[X]) (i : Factor s h) :
    reduction s h (AdjoinRoot.mk h A) i = AdjoinRoot.mk (primeAt s h i) A := rfl

theorem reduction_onto : Function.Surjective (reduction s h) := by
  let I := fun i : Factor s h => Ideal.span {primeAt s h i}
  have pair : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    apply (Ideal.isCoprime_span_singleton_iff _ _).mpr
    apply i.1.1.2.2.coprime_iff_not_dvd.mpr
    intro d
    exact hij (Subtype.ext (Subtype.ext (Subtype.ext (eq_of_monic_of_associated i.1.1.2.1 j.1.1.2.1
      (i.1.1.2.2.associated_of_dvd j.1.1.2.2 d)))))
  intro x
  obtain ⟨A,hA⟩ := Ideal.pi_quotient_surjective pair x
  exact ⟨AdjoinRoot.mk h A,funext hA⟩

theorem unit_test (hh : h ≠ 0) (hs : ∀ P, deg P ≤ h.natDegree → P ∈ s) (x : AdjoinRoot h) :
    starUnit x = ∏ i, nz (reduction s h x i) := by
  obtain ⟨A,rfl⟩ := AdjoinRoot.mk_surjective x
  simp only [starUnit,unit_residue,coprime_test s hh hs]
  split
  next hu =>
    exact (prod_eq_one fun i _ => ite_eq_right
      (fun e => hu i.1 i.2 (AdjoinRoot.mk_eq_zero.mp e))).symm
  next hu =>
    push Not at hu
    obtain ⟨i,hi,hd⟩ := hu
    symm
    apply prod_eq_zero (mem_univ (⟨i,hi⟩ : Factor s h))
    rw [nz,reduce_mk]
    apply ite_eq_left
    exact AdjoinRoot.mk_eq_zero.mpr hd

variable [Fintype K]

theorem quotient_size (hh : h.Monic) [Fintype (AdjoinRoot h)] :
    Fintype.card (AdjoinRoot h) = (Fintype.card K)^h.natDegree := by
  let : Fintype (Monics K h.natDegree) := Fintype.ofEquiv _ (monicEquiv _ _).symm
  exact (Fintype.card_congr (residues hh).symm).trans (monic_card _)

def correction (T : K[X]) :=
  ∏ i ∈ slopeSet (divOn s h), (1 - (2-(if polyAt s i ∣ T then (1:ℝ) else 0))/normOn s i) /
    (1-1/normOn s i)^2

theorem polynomial_intersection [Fintype (AdjoinRoot h)] (hh : h.Monic)
    (hs : ∀ P, deg P ≤ h.natDegree → P ∈ s) (p u : (AdjoinRoot h)ˣ) (T : K[X]) :
    J (perm p u (AdjoinRoot.mk h T)) =
      ((Fintype.card K:ℝ)^h.natDegree)⁻¹ * (totient h)^2 * correction s h T := by
  let : ∀ i : Factor s h, Fintype (AdjoinRoot (primeAt s h i)) := fun i => by
    let : Fintype (Monics K (primeAt s h i).natDegree) := Fintype.ofEquiv _ (monicEquiv _ _).symm
    exact Fintype.ofEquiv _ (residues (h := primeAt s h i) i.1.1.2.1)
  have size (i : Factor s h) :
      (Fintype.card (AdjoinRoot (primeAt s h i)):ℝ) = normOn s i.1 := by
    rw [quotient_size (primeAt s h i) i.1.1.2.1,Nat.cast_pow]
    rfl
  rw [independent_shifts (reduction s h) (reduction_onto s h) (unit_test s h hh.ne_zero hs),
    quotient_size h hh, Nat.cast_pow,totient_product s hh hs,correction]
  simp only [size, reduce_mk,AdjoinRoot.mk_eq_zero]
  let q := (Fintype.card K:ℝ)^h.natDegree
  have hq : 0 < q := by unfold q; positivity
  rw [mul_pow,← mul_assoc,show q⁻¹*q^2=q by field_simp, mul_assoc, ← prod_pow, ← prod_mul_distrib]
  apply congrArg (q * ·)
  rw [← prod_attach (slopeSet (divOn s h))]
  refine prod_congr rfl fun i _ => ?_
  have hg : 1 < normOn s i.1 := lt_of_lt_of_le (by norm_num) (norm_ge i.1.1)
  have hp : 0 < normOn s i.1 := by linarith
  have ht : 0 < 1-1/normOn s i.1 := sub_pos.mpr ((div_lt_one hp).mpr hg)
  unfold primeAt
  field_simp

end
end AffineShiftedStrip.Places
