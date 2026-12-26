import AlgebraicLifting.Intersection.EdgeGeometry
import Mathlib

/-! Pick's theorem identifies the planar Ehrhart polynomial, including its negative evaluations. -/

set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Ehrhart

open Intersection Intersection.Edge MeasureTheory Set Polynomial
open scoped Pointwise

/-- A lattice polygon representing the dilation, with the directed perimeter
scaled by exactly the multiplicity. The zero dilation is the singleton origin. -/
theorem polygon_dilate (P : Polygon) (t : ℕ) :
    ∃ Q : Polygon, Q.body = (t : ℝ) • P.body ∧ Q.perimeter = t * P.perimeter := by
  induction t with
  | zero =>
    let O : Polygon := ⟨{0},Finset.singleton_nonempty _⟩
    have e : O + O = O := by
      apply Polygon.ext
      change ({0} : Finset (ℤ × ℤ)) + {0} = {0}
      rw [Finset.singleton_add_singleton,zero_add]
    have h := O.perimeter_add O
    rw [e] at h
    obtain ⟨v,hv⟩ := P.ne
    have hn : P.body.Nonempty := ⟨_,Pick.mem_hull hv⟩
    refine ⟨O,?_,by push_cast; linarith only [h]⟩
    rw [Nat.cast_zero,Set.zero_smul_set hn]
    change Pick.latticeHull {0} = {(0:ℝ × ℝ)}
    simp [Pick.latticeHull,Pick.embed]
  | succ t ih =>
    obtain ⟨Q,hQ,hper⟩ := ih
    refine ⟨Q+P,?_,?_⟩
    · have hc : Convex ℝ P.body := Pick.convex_hull _
      rw [Polygon.body_add,hQ,Nat.cast_succ,hc.add_smul (Nat.cast_nonneg _) zero_le_one,one_smul]
    rw [Polygon.perimeter_add,hper,Nat.cast_succ,add_mul,one_mul]

theorem planar_volume_dilate (S : Set (ℝ × ℝ)) (t : ℕ) :
    volume.real ((t : ℝ) • S) = (t : ℝ)^2 * volume.real S := by
  rw [Measure.real,Measure.real,Measure.volume_eq_prod,
    Measure.addHaar_smul_of_nonneg _ (Nat.cast_nonneg _),Module.finrank_prod,Module.finrank_self,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]

/-- Boundary count is homogeneous of degree one. -/
theorem polygon_boundary_dilate (P : Polygon) (hi : (interior P.body).Nonempty)
    {t : ℕ} (ht : 0 < t) :
    Pick.boundary ((t : ℝ) • P.body) = t * Pick.boundary P.body := by
  obtain ⟨Q,hQ,hper⟩ := polygon_dilate P t
  have h : (interior Q.body).Nonempty := by
    rw [hQ,interior_smul₀ (Nat.cast_pos.mpr ht).ne']
    exact hi.smul_set
  rw [Q.perimeter_eq_boundary h,P.perimeter_eq_boundary hi,hQ] at hper
  exact_mod_cast hper

def pickPolynomial (S : Set (ℝ × ℝ)) : ℝ[X] :=
  C (volume.real S) * X^2 + C ((Pick.boundary S : ℝ)/2) * X + 1

theorem pick_eval (S : Set (ℝ × ℝ)) (x : ℝ) :
    (pickPolynomial S).eval x = volume.real S * x^2 + (Pick.boundary S : ℝ)/2 * x + 1 := by
  simp [pickPolynomial]

theorem polygon_closed (P : Polygon) (hi : (interior P.body).Nonempty) (t : ℕ) :
    (pickPolynomial P.body).eval (t : ℝ) = Pick.count ((t : ℝ) • P.body) := by
  obtain ⟨Q,hQ,hper⟩ := polygon_dilate P t
  have h := Q.pick_closed
  rw [hQ,hper,P.perimeter_eq_boundary hi,planar_volume_dilate] at h
  rw [pick_eval]
  linarith only [h]

theorem polygon_negative (P : Polygon) (hi : (interior P.body).Nonempty)
    {t : ℕ} (ht : 0 < t) :
    (pickPolynomial P.body).eval (-(t : ℝ)) = Pick.count ((t : ℝ) • interior P.body) := by
  obtain ⟨Q,hQ,_⟩ := polygon_dilate P t
  have h : (interior Q.body).Nonempty := by
    rw [hQ,interior_smul₀ (Nat.cast_pos.mpr ht).ne']
    exact hi.smul_set
  have he : 2 * volume.real Q.body =
      2 * (Pick.inside Q.body : ℝ) + Pick.boundary Q.body - 2 :=
    Pick.pick_theorem Q.pts Q.ne h
  rw [hQ,planar_volume_dilate,polygon_boundary_dilate P hi ht,Nat.cast_mul,Pick.inside,
    interior_smul₀ (Nat.cast_pos.mpr ht).ne'] at he
  rw [pick_eval]
  linarith only [he]

theorem polygon_coefficients (P : Polygon) (hi : (interior P.body).Nonempty) :
    (pickPolynomial P.body).natDegree = 2 ∧
    (pickPolynomial P.body).leadingCoeff = volume.real P.body ∧
    (pickPolynomial P.body).coeff 1 = (Pick.boundary P.body : ℝ)/2 ∧
    (pickPolynomial P.body).coeff 0 = 1 := by
  have hμ : 0 < volume.real P.body := ENNReal.toReal_pos
    (ne_of_gt ((isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)))
    (Pick.compact_hull P.pts).measure_ne_top
  have hd : (pickPolynomial P.body).natDegree = 2 := by
    rw [pickPolynomial,add_assoc,natDegree_add_eq_left_of_natDegree_lt,
      natDegree_C_mul_X_pow _ _ hμ.ne']
    rw [natDegree_C_mul_X_pow _ _ hμ.ne']
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    rw [max_lt_iff]
    exact ⟨lt_of_le_of_lt natDegree_mul_le (by simp),by simp⟩
  refine ⟨hd,?_,?_,?_⟩
  · rw [leadingCoeff,hd]
    simp only [pickPolynomial,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_one]
    norm_num
  · simp only [pickPolynomial,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_one]
    norm_num
  simp only [pickPolynomial,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_one]
  norm_num

theorem polygon_linear_edges (P : Polygon) (hi : (interior P.body).Nonempty) :
    (pickPolynomial P.body).coeff 1 =
      (∑ e ∈ P.edges, (Int.gcd (P.displacement e).1 (P.displacement e).2 : ℝ))/2 := by
  rw [(polygon_coefficients P hi).2.2.1,← P.perimeter_eq_boundary hi,P.perimeter_gcd]

/-- The identity is an equality of polynomials, for any polynomial
representing the count at all nonnegative integral arguments. -/
theorem pick_ehrhart {V : Finset (ℤ × ℤ)} (hV : V.Nonempty)
    (hi : (interior (Pick.latticeHull V)).Nonempty) {p : ℝ[X]}
    (hp : ∀ t : ℕ, p.eval (t : ℝ) = Pick.count ((t : ℝ) • Pick.latticeHull V)) :
    p = C (volume.real (Pick.latticeHull V)) * X^2 +
      C ((Pick.boundary (Pick.latticeHull V) : ℝ)/2) * X + 1 := by
  change p = pickPolynomial (Pick.latticeHull V)
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
  rintro _ ⟨t,rfl⟩
  exact (hp t).trans (polygon_closed ⟨V,hV⟩ hi t).symm

end AlgebraicLifting.Ehrhart
